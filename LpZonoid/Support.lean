module

public import LpZonoid.BodyVolume
public import LpZonoid.Statement

@[expose] public section

/-!
# Support functions and Firey sums
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal Pointwise

namespace LpZonoid

variable {κ ι m : Type*} [Fintype κ] [Fintype ι] [Fintype m]

theorem exists_dot (f : (κ → ℝ) →L[ℝ] ℝ) : ∃ v : κ → ℝ, ∀ x, f x = v ⬝ᵥ x := by
  classical
  refine ⟨fun k => f (Pi.single k 1), fun x => ?_⟩
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp [dotProduct, mul_comm]

theorem exists_max {p q : ℝ} (hpq : p.HolderConjugate q) (b : ι → κ → ℝ) (v : κ → ℝ) :
    ∃ y ∈ lqBody q 1 b, v ⬝ᵥ y = hp p b v ^ p⁻¹ := by
  have hq := hpq.symm.pos
  rcases (hp_nonneg p b v).eq_or_lt with h | h
  · refine ⟨0, ⟨0, fun _ => le_rfl, by simp [Real.zero_rpow hq.ne'], by simp⟩, ?_⟩
    rw [← h, Real.zero_rpow (inv_ne_zero hpq.pos.ne'), dotProduct_zero]
  · have h1 := grad_mem hpq b (le_refl (hp p b v))
    rw [lqBody_smul hq h] at h1
    obtain ⟨y, hy, e⟩ := h1
    refine ⟨y, hy, ?_⟩
    have h2 := grad_dot_self hpq.lt b v
    rw [← e] at h2
    simp only [dotProduct_smul, smul_eq_mul] at h2
    have h3 : 0 < hp p b v ^ q⁻¹ := Real.rpow_pos_of_pos h _
    refine mul_left_cancel₀ h3.ne' (h2.trans ?_)
    rw [← Real.rpow_add h, add_comm, hpq.inv_add_inv_eq_one, Real.rpow_one]

theorem dot_le {p q : ℝ} (hpq : p.HolderConjugate q) {b : ι → κ → ℝ} {x : κ → ℝ}
    (hx : x ∈ lqBody q 1 b) (u : κ → ℝ) : u ⬝ᵥ x ≤ hp p b u ^ p⁻¹ := by
  obtain ⟨c, hc, hs, rfl⟩ := hx
  have h1 : u ⬝ᵥ ∑ i, c i • b i ≤ ∑ i, max (u ⬝ᵥ b i) 0 * c i := by
    rw [dotProduct_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hc i)
  have h2 := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun i => max (u ⬝ᵥ b i) 0) (g := c) (fun i _ => le_max_right _ _) (fun i _ => hc i)
  have h3 : (∑ i, c i ^ q) ^ (1 / q) ≤ 1 :=
    Real.rpow_le_one (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hc i) _) hs
      (one_div_nonneg.2 hpq.symm.pos.le)
  refine h1.trans (h2.trans ?_)
  rw [one_div p]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (hp_nonneg p b u) _) h3

theorem lqBody_eq {p q : ℝ} (hpq : p.HolderConjugate q) {b : ι → κ → ℝ}
    (hcl : IsClosed (lqBody q 1 b)) :
    lqBody q 1 b = {x | ∀ u, u ⬝ᵥ x ≤ hp p b u ^ p⁻¹} := by
  refine Subset.antisymm (fun x hx u => dot_le hpq hx u) fun x hx => ?_
  by_contra h
  obtain ⟨f, s, h1, h2⟩ := geometric_hahn_banach_closed_point
    (convex_lqBody hpq.symm.lt.le 1 b) hcl h
  obtain ⟨v, hv⟩ := exists_dot f
  obtain ⟨y, hy, e⟩ := exists_max hpq b v
  have h3 := h1 y hy
  rw [hv, e] at h3
  rw [hv] at h2
  exact absurd (hx v) (not_le.2 (h3.trans h2))

theorem supp_lqBody {p q : ℝ} (hpq : p.HolderConjugate q) (b : ι → κ → ℝ) (u : κ → ℝ) :
    supp (lqBody q 1 b) u = hp p b u ^ p⁻¹ := by
  obtain ⟨y, hy, e⟩ := exists_max hpq b u
  refine IsGreatest.csSup_eq ⟨⟨y, hy, e⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact dot_le hpq hx u

omit [Fintype κ] in
theorem supp_neg [Fintype κ] (K : Set (κ → ℝ)) (u : κ → ℝ) : supp (-K) u = supp K (-u) := by
  unfold supp
  congr 1
  ext s
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨-x, hx, by simp⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨-x, by simpa using hx, by simp⟩

end LpZonoid

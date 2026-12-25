module

public import LpZonoid.Finite
public import LpZonoid.Limit

@[expose] public section

/-!
# The inequality for asymmetric `L_p`-zonoids
-/

open MeasureTheory Set Matrix Filter Topology Metric
open scoped ENNReal Pointwise

namespace LpZonoid

variable {κ m : Type*} [Fintype κ] [Fintype m]

theorem zonotope_eq {p q : ℝ} (hpq : p.HolderConjugate q) (a : m → κ → ℝ) :
    zonotope p a = lqBody q 1 a :=
  (lqBody_eq hpq (isCompact_lqBody hpq.symm.pos a).isClosed).symm

theorem hp_dbl (p : ℝ) (a : m → κ → ℝ) (u : κ → ℝ) : hp p (dbl a) u = hp p a u + hp p a (-u) := by
  unfold hp
  rw [Fintype.sum_sum_type]
  simp [dbl]

theorem firey_zonotope {p q : ℝ} (hpq : p.HolderConjugate q) (a : m → κ → ℝ) :
    firey p (zonotope p a) (-zonotope p a) = lqBody q 1 (dbl a) := by
  rw [lqBody_eq hpq (isCompact_lqBody hpq.symm.pos _).isClosed, zonotope_eq hpq, firey]
  ext x
  have e : ∀ u, (hp p a u ^ p⁻¹) ^ p = hp p a u := fun u => by
    rw [← Real.rpow_mul (hp_nonneg _ _ _), inv_mul_cancel₀ hpq.pos.ne', Real.rpow_one]
  simp only [supp_neg, supp_lqBody hpq, e, hp_dbl]

theorem zero_mem_zonotope (p : ℝ) (a : m → κ → ℝ) : (0 : κ → ℝ) ∈ zonotope p a := fun u => by
  rw [dotProduct_zero]; exact Real.rpow_nonneg (hp_nonneg p a u) _

theorem IsZonoid.zero_mem {p : ℝ} {Z : Set (κ → ℝ)} (h : IsZonoid p Z) : (0 : κ → ℝ) ∈ Z := by
  obtain ⟨hc, N, a, hlim⟩ := h
  have : (0 : κ → ℝ) ∈ closure Z := by
    rw [mem_closure_iff_infEDist_zero]
    refine le_antisymm (ge_of_tendsto hlim (.of_forall fun k => ?_)) zero_le
    exact infEDist_le_hausdorffEDist_of_mem (zero_mem_zonotope p (a k))
  rwa [hc.isClosed.closure_eq] at this

/-- The volume inequality for asymmetric `L_p`-zonoids. -/
theorem volume_firey_neg_le {p : ℝ} (hp : 1 < p) {Z : Set (κ → ℝ)} (hZ : IsZonoid p Z) :
    volume (firey p Z (-Z)) ≤ 2 ^ Fintype.card κ * volume Z := by
  have h0 := hZ.zero_mem
  obtain ⟨hc, N, a, hlim⟩ := hZ
  have hpq := Real.HolderConjugate.conjExponent hp
  have hK : ∀ k, IsCompact (zonotope p (a k)) := fun k => by
    rw [zonotope_eq hpq]; exact isCompact_lqBody hpq.symm.pos _
  refine (volume_firey_le_liminf hp.le hc h0 hK (fun k => zero_mem_zonotope _ _) hlim).trans ?_
  have h1 : ∀ k, volume (firey p (zonotope p (a k)) (-zonotope p (a k))) ≤
      2 ^ Fintype.card κ * volume (zonotope p (a k)) := fun k => by
    rw [firey_zonotope hpq, zonotope_eq hpq]; exact volume_lqBody_dbl_le hpq _
  calc _ ≤ limsup (fun k => 2 ^ Fintype.card κ * volume (zonotope p (a k))) atTop :=
        (liminf_le_liminf (.of_forall h1)).trans (liminf_le_limsup)
    _ = 2 ^ Fintype.card κ * limsup (fun k => volume (zonotope p (a k))) atTop :=
        ENNReal.limsup_const_mul_of_ne_top (by finiteness)
    _ ≤ _ := by gcongr; exact limsup_volume_le hc hlim

end LpZonoid

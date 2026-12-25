module

public import LpZonoid.Equality
public import LpZonoid.Zonoid

@[expose] public section

/-!
# The equality cases in terms of linear images of the positive part of the `ℓ_q` ball
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal Pointwise

namespace LpZonoid

variable {κ m : Type*} [Fintype κ] [Fintype m] [DecidableEq κ]

theorem image_posBall (q : ℝ) (T : (κ → ℝ) →ₗ[ℝ] κ → ℝ) :
    T '' posBall q κ = lqBody q 1 fun k => T (Pi.single k 1) := by
  have e : ∀ c, T c = ∑ k, c k • T (Pi.single k 1) := fun c => by
    rw [T.pi_apply_eq_sum_univ c]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; ext j; simp [Pi.single_apply, eq_comm]
  ext x
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, rfl⟩; exact ⟨c, h1, h2, (e c).symm⟩
  · rintro ⟨c, h1, h2, rfl⟩; exact ⟨c, ⟨h1, h2⟩, e c⟩

theorem exists_equiv_iff {b : κ → κ → ℝ} (hb : (rowM b id).det ≠ 0) :
    ∃ T : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ), ∀ k, T (Pi.single k 1) = b k := by
  have hinj : Function.Injective (Matrix.vecMulLinear (rowM b id)) := by
    intro x y h
    have h1 := congrArg (fun z => z ᵥ* (rowM b id)⁻¹) h
    simp only [Matrix.vecMulLinear_apply, vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hb), vecMul_one] at h1
    exact h1
  refine ⟨LinearEquiv.ofInjectiveEndo _ hinj, fun k => ?_⟩
  rw [LinearEquiv.coe_ofInjectiveEndo, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
  rfl

theorem det_equiv_ne_zero (T : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ)) :
    (rowM (fun k => T (Pi.single k 1)) id).det ≠ 0 := by
  have h : LinearIndependent ℝ fun k => T (Pi.single k 1) := by
    have h1 := (Pi.basisFun ℝ κ).linearIndependent.map' T.toLinearMap T.ker
    convert h1 using 1
    ext k; simp
  exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 h))

theorem simplicial_equiv (T : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ)) : Simplicial fun k => T (Pi.single k 1) :=
  ⟨id, det_equiv_ne_zero T, fun k => Or.inr ⟨k, 1, zero_le_one, (one_smul _ _).symm⟩⟩

theorem max_smul_rpow {p t s : ℝ} (ht : 0 ≤ t) : max (t * s) 0 ^ p = t ^ p * max s 0 ^ p := by
  rw [← Real.mul_rpow ht (le_max_right _ _)]
  congr 1
  rcases le_total s 0 with h | h
  · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht h), mul_zero]
  · rw [max_eq_left h, max_eq_left (mul_nonneg ht h)]

/-- A simplicial family generates a linear image of the positive part of the ball. -/
theorem exists_equiv_of_simplicial {p q : ℝ} (hpq : p.HolderConjugate q) {a : m → κ → ℝ}
    (hs : Simplicial a) :
    ∃ T : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ), lqBody q 1 a = T '' posBall q κ := by
  obtain ⟨f, hf, hi⟩ := hs
  have hp := hpq.pos
  have h1 : ∀ i, ∃ τ : κ → ℝ, (∀ k, 0 ≤ τ k) ∧
      ∀ u, max (u ⬝ᵥ a i) 0 ^ p = ∑ k, τ k * max (u ⬝ᵥ a (f k)) 0 ^ p := by
    intro i
    rcases hi i with h | ⟨k, t, ht, h⟩
    · exact ⟨0, fun _ => le_rfl, fun u => by simp [h, Real.zero_rpow hp.ne']⟩
    · refine ⟨Pi.single k (t ^ p), fun l => ?_, fun u => ?_⟩
      · by_cases hl : l = k
        · subst hl; simpa using Real.rpow_nonneg ht p
        · simp [hl]
      · rw [h, dotProduct_smul, smul_eq_mul, max_smul_rpow ht]
        simp [Pi.single_apply]
  choose τ hτ0 hτ using h1
  let s : κ → ℝ := fun k => ∑ i, τ i k
  have hs0 : ∀ k, 0 < s k := by
    intro k
    classical
    have h2 := hτ (f k) (dual a (fun i => if i = f k then 1 else 0) f)
    simp only [dual_dot hf, (inj_of_det hf).eq_iff, if_true, max_eq_left zero_le_one,
      Real.one_rpow] at h2
    have h3 : ∑ l, τ (f k) l * max (if l = k then (1 : ℝ) else 0) 0 ^ p = τ (f k) k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [hl, Real.zero_rpow hp.ne']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h3] at h2
    calc (0 : ℝ) < τ (f k) k := by rw [← h2]; exact one_pos
      _ ≤ s k := Finset.single_le_sum (f := fun i => τ i k) (fun i _ => hτ0 i k)
          (Finset.mem_univ _)
  let b : κ → κ → ℝ := fun k => (s k) ^ p⁻¹ • a (f k)
  have hbdet : (rowM b id).det ≠ 0 := by
    have e : rowM b id = Matrix.of fun k l => (s k) ^ p⁻¹ * rowM a f k l := by
      ext k l; simp [rowM, b]
    rw [e, Matrix.det_mul_column]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ =>
      (Real.rpow_pos_of_pos (hs0 k) _).ne') hf
  obtain ⟨T, hT⟩ := exists_equiv_iff hbdet
  refine ⟨T, ?_⟩
  have e1 : (T '' posBall q κ : Set (κ → ℝ)) = lqBody q 1 b := by
    have := image_posBall q T.toLinearMap
    simp only [LinearEquiv.coe_coe, hT] at this
    exact this
  rw [e1, ← zonotope_eq hpq, ← zonotope_eq hpq, zonotope, zonotope]
  have e2 : ∀ u, ∑ i, max (u ⬝ᵥ a i) 0 ^ p = ∑ k, max (u ⬝ᵥ b k) 0 ^ p := by
    intro u
    rw [Finset.sum_congr rfl fun i _ => hτ i u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [b, s, dotProduct_smul, smul_eq_mul]
    rw [max_smul_rpow (Real.rpow_nonneg (hs0 k).le _), ← Real.rpow_mul (hs0 k).le,
      inv_mul_cancel₀ hp.ne', Real.rpow_one, Finset.sum_mul]
  simp only [e2]

/-- The linear images of the positive part of the ball satisfy equality. -/
theorem volume_firey_image {p q : ℝ} (hpq : p.HolderConjugate q)
    (T : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ)) :
    volume (firey p (T '' posBall q κ) (-(T '' posBall q κ))) =
      2 ^ Fintype.card κ * volume (T '' posBall q κ) := by
  have e : (T '' posBall q κ : Set (κ → ℝ)) = lqBody q 1 fun k => T (Pi.single k 1) :=
    image_posBall q T.toLinearMap
  rw [e, ← zonotope_eq hpq, firey_zonotope hpq, zonotope_eq hpq]
  exact eq_of_simplicial hpq (simplicial_equiv T)

/-- The equality cases for asymmetric `L_p`-zonotopes. -/
theorem volume_firey_zonotope_eq_iff {p q : ℝ} (hpq : p.HolderConjugate q) (a : m → κ → ℝ) :
    volume (firey p (zonotope p a) (-zonotope p a)) =
        2 ^ Fintype.card κ * volume (zonotope p a) ↔
      volume (zonotope p a) = 0 ∨
        ∃ T : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ), zonotope p a = T '' posBall q κ := by
  constructor
  · intro h
    rw [firey_zonotope hpq, zonotope_eq hpq, volume_eq_iff hpq] at h
    rw [zonotope_eq hpq]
    exact h.imp_right (exists_equiv_of_simplicial hpq)
  · rintro (h | ⟨T, hT⟩)
    · rw [firey_zonotope hpq, zonotope_eq hpq, volume_eq_iff hpq]
      rw [zonotope_eq hpq] at h; exact Or.inl h
    · rw [hT]; exact volume_firey_image hpq T

end LpZonoid

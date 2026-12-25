module

public import LpZonoid.Equality
public import LpZonoid.Statement

@[expose] public section

/-!
# Orthogonal projections of `ℓ_q` balls
-/

open MeasureTheory Set Matrix Module
open scoped ENNReal Pointwise

namespace LpZonoid

variable {κ m : Type*} [Fintype κ] [Fintype m]

/-! ### Finite families in coordinates -/

theorem image_ball {q : ℝ} (hq : 0 < q) (a : m → κ → ℝ) :
    (fun x : m → ℝ => ∑ i, x i • a i) '' {x | ∑ i, |x i| ^ q ≤ 1} = lqBody q 1 (dbl a) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Sum.elim (fun i => max (x i) 0) fun i => max (-x i) 0, ?_, ?_, ?_⟩
    · rintro (i | i) <;> exact le_max_right _ _
    · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hx
      simp only [Sum.elim_inl, Sum.elim_inr]
      rcases le_total (x i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), Real.zero_rpow hq.ne', zero_add,
          abs_of_nonpos h]
      · rw [max_eq_left h, max_eq_right (by linarith), Real.zero_rpow hq.ne', add_zero,
          abs_of_nonneg h]
    · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Sum.elim_inl, Sum.elim_inr, dbl]
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
      congr 1
      rcases le_total (x i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rintro ⟨c, hc, hs, rfl⟩
    refine ⟨fun i => c (.inl i) - c (.inr i), ?_, ?_⟩
    · refine le_trans ?_ hs
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := hc (.inl i)
      have h2 := hc (.inr i)
      rcases le_total (c (.inl i)) (c (.inr i)) with h | h
      · calc |c (.inl i) - c (.inr i)| ^ q ≤ c (.inr i) ^ q := by
              refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq.le
              rw [abs_le]; constructor <;> linarith
          _ ≤ _ := le_add_of_nonneg_left (Real.rpow_nonneg h1 _)
      · calc |c (.inl i) - c (.inr i)| ^ q ≤ c (.inl i) ^ q := by
              refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq.le
              rw [abs_le]; constructor <;> linarith
          _ ≤ _ := le_add_of_nonneg_right (Real.rpow_nonneg h2 _)
    · simp only
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [dbl, Sum.elim_inl, Sum.elim_inr]
      rw [smul_neg, sub_smul, sub_eq_add_neg]

theorem image_pos (q : ℝ) (a : m → κ → ℝ) :
    (fun x : m → ℝ => ∑ i, x i • a i) '' {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ^ q ≤ 1} =
      lqBody q 1 a := by
  ext y
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨x, h1, h2, rfl⟩
  · rintro ⟨x, h1, h2, rfl⟩; exact ⟨x, ⟨h1, h2⟩, rfl⟩

theorem volume_one_le (a : m → κ → ℝ) :
    volume (lqBody 1 1 (dbl a)) ≤ 2 ^ Fintype.card κ * volume (lqBody 1 1 a) := by
  have h1 : lqBody 1 1 a = poly (fun _ => 1) a := by simp [lqBody, poly]
  have h2 : lqBody 1 1 (dbl a) = poly ((fun _ : m => (1 : ℝ)) ∘ fold) (dbl a) := by
    simp [lqBody, poly]
  rw [h1, h2]
  exact volume_poly_dbl_le (fun _ => one_pos) a

theorem volume_cube (a : m → κ → ℝ) :
    volume ((fun x : m → ℝ => ∑ i, x i • a i) '' {x | ∀ i, |x i| ≤ 1}) =
      2 ^ Fintype.card κ *
        volume ((fun x : m → ℝ => ∑ i, x i • a i) '' {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}) := by
  have e : (fun x : m → ℝ => ∑ i, x i • a i) '' {x | ∀ i, |x i| ≤ 1} =
      (fun y => y + ∑ i, a i) ⁻¹'
        ((2 : ℝ) • (fun x : m → ℝ => ∑ i, x i • a i) '' {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, ⟨fun i => (x i + 1) / 2, fun i => ?_, rfl⟩, ?_⟩
      · have := abs_le.1 (hx i); constructor <;> linarith
      · simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show 2 * ((x i + 1) / 2) = x i + 1 by ring, add_smul, one_smul]
    · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
      refine ⟨fun i => 2 * x i - 1, fun i => ?_, ?_⟩
      · have := hx i; rw [abs_le]; constructor <;> linarith
      · simp only at h
        have h' := eq_sub_of_add_eq h.symm
        rw [h']
        simp only [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, sub_smul, one_smul]
  rw [e, measure_preimage_add_right, Measure.addHaar_smul]
  simp

/-! ### Volume on a subspace -/

variable (E : Submodule ℝ (Eu m))

/-- The coordinates of the projections of the standard basis vectors. -/
noncomputable def gen (i : m) (k : Fin (finrank ℝ E)) : ℝ := (stdOrthonormalBasis ℝ E k : Eu m) i

theorem volE_eq (S : Set E) :
    volE E S = volume ((stdOrthonormalBasis ℝ E).toBasis.equivFunL '' S) := by
  set b := (stdOrthonormalBasis ℝ E).toBasis
  have h1 := b.map_addHaar b.equivFunL
  have h2 : b.map b.equivFunL.toLinearEquiv = Pi.basisFun ℝ (Fin (finrank ℝ E)) := by
    refine Basis.eq_of_apply_eq fun k => ?_
    ext l
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [h2, Basis.addHaar_def (Pi.basisFun ℝ (Fin (finrank ℝ E))), Basis.parallelepiped_basisFun,
    addHaarMeasure_eq_volume_pi] at h1
  have h3 := b.equivFunL.toHomeomorph.toMeasurableEquiv.map_apply (μ := b.addHaar)
    (b.equivFunL '' S)
  rw [← h1]
  refine Eq.trans ?_ h3.symm
  change b.addHaar S = b.addHaar (b.equivFunL ⁻¹' (b.equivFunL '' S))
  rw [preimage_image_eq S b.equivFunL.injective]

theorem coord_proj (x : Eu m) :
    (stdOrthonormalBasis ℝ E).toBasis.equivFunL (E.orthogonalProjectionOnto x) =
      ∑ i, x i • gen E i := by
  ext k
  have h1 : (stdOrthonormalBasis ℝ E).toBasis.equivFunL (E.orthogonalProjectionOnto x) k =
      inner ℝ (stdOrthonormalBasis ℝ E k) (E.orthogonalProjectionOnto x) := by
    simp [OrthonormalBasis.repr_apply_apply]
  rw [h1, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, PiLp.inner_apply]
  simp [gen]

theorem volE_proj (K : Set (m → ℝ)) :
    volE E (E.orthogonalProjectionOnto '' {x : Eu m | (fun i => x i) ∈ K}) =
      volume ((fun x : m → ℝ => ∑ i, x i • gen E i) '' K) := by
  rw [volE_eq, image_image]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, (coord_proj E x).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨WithLp.toLp 2 x, hx, coord_proj E _⟩

theorem volE_ball {q : ℝ} (hq : 0 < q) :
    volE E (E.orthogonalProjectionOnto '' lqBall q m) = volume (lqBody q 1 (dbl (gen E))) := by
  rw [← image_ball hq]; exact volE_proj E {x | ∑ i, |x i| ^ q ≤ 1}

theorem volE_ballPos (q : ℝ) :
    volE E (E.orthogonalProjectionOnto '' lqBallPos q m) = volume (lqBody q 1 (gen E)) := by
  rw [← image_pos]; exact volE_proj E {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ^ q ≤ 1}

/-- The inequality for projections of `ℓ_q` balls, `1 ≤ q < ∞`. -/
theorem volE_proj_ball_le {q : ℝ} (hq : 1 ≤ q) :
    volE E (E.orthogonalProjectionOnto '' lqBall q m) ≤
      2 ^ finrank ℝ E * volE E (E.orthogonalProjectionOnto '' lqBallPos q m) := by
  rw [volE_ball E (by linarith), volE_ballPos]
  rcases hq.eq_or_lt with rfl | hq
  · simpa using volume_one_le (gen E)
  · simpa using volume_lqBody_dbl_le (Real.HolderConjugate.conjExponent hq).symm (gen E)

/-- For `q = ∞` equality always holds. -/
theorem volE_proj_cube :
    volE E (E.orthogonalProjectionOnto '' cube m) =
      2 ^ finrank ℝ E * volE E (E.orthogonalProjectionOnto '' cubePos m) := by
  have h1 := volE_proj E {x : m → ℝ | ∀ i, |x i| ≤ 1}
  have h2 := volE_proj E {x : m → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
  refine h1.trans (((volume_cube (gen E)).trans ?_).trans (congrArg _ h2.symm))
  simp

end LpZonoid

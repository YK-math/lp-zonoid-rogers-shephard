module

public import LpZonoid.Projection
public import LpZonoid.Zonoid

@[expose] public section

/-!
# The equality cases for projections
-/

open MeasureTheory Set Matrix Module
open scoped ENNReal Pointwise

namespace LpZonoid

variable {κ m : Type*} [Fintype κ] [Fintype m]

theorem volume_lqBody_ne_zero [DecidableEq κ] {p q : ℝ} (hpq : p.HolderConjugate q)
    {a : m → κ → ℝ} {f : κ → m} (hf : (rowM a f).det ≠ 0) : volume (lqBody q 1 a) ≠ 0 := by
  classical
  have h1 : poly (fun _ => 1) (a ∘ f) ⊆ lqBody q 1 (a ∘ f) := by
    rintro _ ⟨c, hc, hs, rfl⟩
    refine ⟨c, hc, (Finset.sum_le_sum fun k _ => ?_).trans hs, rfl⟩
    have h2 : c k ≤ 1 := by
      have := Finset.single_le_sum (f := fun k => c k * 1) (fun k _ => by simpa using hc k)
        (Finset.mem_univ k)
      simp only [mul_one] at this hs
      exact this.trans hs
    calc c k ^ q ≤ c k ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge_of_imp (hc k) h2 hpq.symm.lt.le
            (by intro _ h; exact absurd h hpq.symm.pos.ne')
      _ = c k * 1 := by rw [Real.rpow_one, mul_one]
  have h3 : lqBody q 1 (a ∘ f) ⊆ lqBody q 1 a := by
    rw [← zonotope_eq hpq, ← zonotope_eq hpq]
    intro x hx u
    refine (hx u).trans (Real.rpow_le_rpow (hp_nonneg p (a ∘ f) u) ?_ (inv_nonneg.2 hpq.pos.le))
    rw [sum_split (inj_of_det hf) fun i => max (u ⬝ᵥ a i) 0 ^ p]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (le_max_right _ _) _)
  intro h
  have h4 := measure_mono_null (h1.trans h3) h
  rw [volume_simplex (a ∘ f) fun _ => one_pos] at h4
  refine mul_ne_zero ?_ simplexVol_ne_zero h4
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  exact mul_pos (abs_pos.2 hf) (Finset.prod_pos fun k _ => by norm_num)

variable (E : Submodule ℝ (Eu m))

theorem sum_gen (u : Fin (finrank ℝ E) → ℝ) (i : m) :
    u ⬝ᵥ gen E i = (∑ k, u k • (stdOrthonormalBasis ℝ E k : Eu m)) i := by
  simp [gen, dotProduct]

theorem linInd_std : LinearIndependent ℝ fun k => (stdOrthonormalBasis ℝ E k : Eu m) := by
  have := (stdOrthonormalBasis ℝ E).toBasis.linearIndependent.map' E.subtype E.ker_subtype
  convert this using 1
  ext k; simp

theorem gen_inj {u : Fin (finrank ℝ E) → ℝ} (h : ∀ i, u ⬝ᵥ gen E i = 0) : u = 0 := by
  have h1 : ∑ k, u k • (stdOrthonormalBasis ℝ E k : Eu m) = 0 := by
    ext i; rw [← sum_gen, h]; rfl
  exact funext (Fintype.linearIndependent_iff.1 (linInd_std E) u h1)

theorem exists_det_gen : ∃ f, (rowM (gen E) f).det ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 := det_sum_vecMulVec (fun _ => (1 : ℝ)) (gen E)
  have h2 : ∑ i, (1 : ℝ) • vecMulVec (gen E i) (gen E i) = 1 := by
    ext k l
    have h3 := orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ E).orthonormal l k
    rw [Submodule.coe_inner, PiLp.inner_apply] at h3
    simp only [one_smul, Matrix.sum_apply, vecMulVec_apply, Matrix.one_apply]
    rw [show (if k = l then (1 : ℝ) else 0) = if l = k then 1 else 0 by simp [eq_comm], ← h3]
    simp [gen]
  have h4 : ∑ f : Fin (finrank ℝ E) → m, (Matrix.of fun k => gen E (f k)).det ^ 2 *
      ∏ _k : Fin (finrank ℝ E), (1 : ℝ) = 0 :=
    Finset.sum_eq_zero fun f _ => by
      rw [show (Matrix.of fun k => gen E (f k)).det = 0 from hcon f]; ring
  rw [h2, h4, det_one, mul_one] at h1
  exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _) h1

theorem span_eq {w : Fin (finrank ℝ E) → Eu m}
    (h : ∀ k, (stdOrthonormalBasis ℝ E k : Eu m) ∈ Submodule.span ℝ (range w)) :
    Submodule.span ℝ (range w) = E ∧ LinearIndependent ℝ w := by
  have h1 : E ≤ Submodule.span ℝ (range w) := by
    intro x hx
    have h2 := (stdOrthonormalBasis ℝ E).toBasis.sum_repr ⟨x, hx⟩
    have h3 := congrArg E.subtype h2
    rw [map_sum] at h3
    rw [show x = E.subtype ⟨x, hx⟩ from rfl, ← h3]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (by simpa using h k)
  have h2 : finrank ℝ (Submodule.span ℝ (range w)) ≤ finrank ℝ E := by
    have := finrank_range_le_card (R := ℝ) w
    simpa [Set.finrank] using this
  have h3 := Submodule.eq_of_le_of_finrank_le h1 h2
  refine ⟨h3.symm, linearIndependent_iff_card_eq_finrank_span.2 ?_⟩
  rw [Set.finrank, ← h3, Fintype.card_fin]

theorem splitBasis_of_simplicial (h : Simplicial (gen E)) : SplitBasis E := by
  obtain ⟨f, hf, hi⟩ := h
  have h1 : ∀ i, ∃ τ : Fin (finrank ℝ E) → ℝ, (∀ k, 0 ≤ τ k) ∧
      (∀ k l, k ≠ l → τ k = 0 ∨ τ l = 0) ∧ gen E i = ∑ k, τ k • gen E (f k) := by
    intro i
    rcases hi i with h | ⟨k, t, ht, h⟩
    · exact ⟨0, fun _ => le_rfl, fun _ _ _ => Or.inl rfl, by simp [h]⟩
    · refine ⟨Pi.single k t, fun l => ?_, fun l l' hl => ?_, ?_⟩
      · by_cases hl : l = k
        · subst hl; simpa using ht
        · simp [hl]
      · by_cases hl' : l = k
        · subst hl'; exact Or.inr (by simp [hl.symm])
        · exact Or.inl (by simp [hl'])
      · rw [h, Finset.sum_eq_single k]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ _) h
  choose τ h0 hd hτ using h1
  let w : Fin (finrank ℝ E) → Eu m := fun k => WithLp.toLp 2 fun i => τ i k
  have hw : ∀ l, (stdOrthonormalBasis ℝ E l : Eu m) = ∑ k, gen E (f k) l • w k := by
    intro l
    ext i
    have := congrFun (hτ i) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    change gen E i l = _
    rw [this]
    simp [w, mul_comm]
  obtain ⟨-, h3⟩ := span_eq E (w := w) fun l => by
    rw [hw l]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hn : ∀ k, 0 < ‖w k‖ := fun k => norm_pos_iff.2 (h3.ne_zero k)
  refine ⟨fun k => ‖w k‖⁻¹ • w k, fun k => ?_, fun k i => ?_, fun k l hkl i => ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn k).ne']
  · exact mul_nonneg (inv_nonneg.2 (hn k).le) (h0 i k)
  · rcases hd i k l hkl with h | h
    · exact Or.inl (by simp [w, h])
    · exact Or.inr (by simp [w, h])
  · refine (span_eq E fun l => ?_).1
    rw [hw l]
    refine Submodule.sum_mem _ fun k _ => ?_
    have : gen E (f k) l • w k = (gen E (f k) l * ‖w k‖) • (‖w k‖⁻¹ • w k) := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hn k).ne', mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem simplicial_of_splitBasis (h : SplitBasis E) : Simplicial (gen E) := by
  obtain ⟨w, hn, h0, hd, hE⟩ := h
  have h1 : ∀ l, ∃ c : Fin (finrank ℝ E) → ℝ,
      ∑ k, c k • w k = (stdOrthonormalBasis ℝ E l : Eu m) := fun l => by
    have : (stdOrthonormalBasis ℝ E l : Eu m) ∈ Submodule.span ℝ (range w) := by
      rw [hE]; exact Subtype.coe_prop _
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  choose C hC using h1
  have h2 : ∀ k, ∃ i, w k i ≠ 0 := by
    intro k
    by_contra hcon
    push Not at hcon
    have : w k = 0 := by ext i; exact hcon i
    have h3 := hn k
    rw [this, norm_zero] at h3
    exact zero_ne_one h3
  choose f hf using h2
  have h3 : ∀ i k, w k i ≠ 0 → gen E i = w k i • fun l => C l k := by
    intro i k hk
    ext l
    change (stdOrthonormalBasis ℝ E l : Eu m) i = _
    rw [← hC l]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · ring
    · intro k' _ hk'
      rw [(hd k' k hk' i).resolve_right hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : ∀ i, gen E i = 0 ∨ ∃ k, ∃ t : ℝ, 0 ≤ t ∧ gen E i = t • gen E (f k) := by
    intro i
    by_cases hi : ∃ k, w k i ≠ 0
    · obtain ⟨k, hk⟩ := hi
      refine Or.inr ⟨k, w k i / w k (f k), div_nonneg (h0 _ _) (h0 _ _), ?_⟩
      rw [h3 i k hk, h3 (f k) k (hf k), smul_smul, div_mul_cancel₀ _ (hf k)]
    · push Not at hi
      refine Or.inl ?_
      ext l
      change (stdOrthonormalBasis ℝ E l : Eu m) i = 0
      rw [← hC l]
      simp [hi]
  refine ⟨f, fun hdet => ?_, h4⟩
  obtain ⟨u, hu, hu'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine hu (gen_inj E fun i => ?_)
  have h5 : ∀ k, u ⬝ᵥ gen E (f k) = 0 := fun k => by
    rw [dotProduct_comm]; exact congrFun hu' k
  rcases h4 i with h | ⟨k, t, -, h⟩
  · rw [h, dotProduct_zero]
  · rw [h, dotProduct_smul, h5, smul_zero]

/-- The equality cases for `1 < q < ∞`. -/
theorem volE_proj_ball_eq_iff {q : ℝ} (hq : 1 < q) :
    volE E (E.orthogonalProjectionOnto '' lqBall q m) =
        2 ^ finrank ℝ E * volE E (E.orthogonalProjectionOnto '' lqBallPos q m) ↔
      SplitBasis E := by
  have hpq := (Real.HolderConjugate.conjExponent hq).symm
  have h1 := volume_eq_iff hpq (gen E)
  rw [Fintype.card_fin] at h1
  rw [volE_ball E (by linarith), volE_ballPos, h1]
  obtain ⟨f, hf⟩ := exists_det_gen E
  constructor
  · rintro (h | h)
    · exact absurd h (volume_lqBody_ne_zero hpq hf)
    · exact splitBasis_of_simplicial E h
  · exact fun h => Or.inr (simplicial_of_splitBasis E h)

end LpZonoid

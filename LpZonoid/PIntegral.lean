module

public import LpZonoid.Decomp
public import LpZonoid.PiProd
public import LpZonoid.Dens

@[expose] public section

/-!
# The mean volume of the random polytope
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal

namespace LpZonoid

variable {κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J] [DecidableEq κ]

/-- The linear map `t ↦ u` with `u ⬝ᵥ b (f k) = t k`. -/
noncomputable def solve (b : ι → κ → ℝ) (f : κ → ι) (t : κ → ℝ) : κ → ℝ := (rowM b f)⁻¹ *ᵥ t

omit [Fintype J] in
theorem dual_eq_solve (b : ι → κ → ℝ) (ρ : ι → J) (f : κ → ι) (r : J → ℝ) :
    dual b (r ∘ ρ) f = solve b f (r ∘ ρ ∘ f) := rfl

theorem solve_mulVec {b : ι → κ → ℝ} {f : κ → ι} (hf : (rowM b f).det ≠ 0) (u : κ → ℝ) :
    solve b f (rowM b f *ᵥ u) = u := by
  rw [solve, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hf), one_mulVec]

omit [Fintype J] in
theorem Opp.injective {ρ : ι → J} {b : ι → κ → ℝ} (H : Opp ρ b) {f : κ → ι}
    (hf : (rowM b f).det ≠ 0) : Function.Injective (ρ ∘ f) := by
  intro k l h
  by_contra hkl
  have hne : f k ≠ f l := fun h' => hkl (inj_of_det hf h')
  have h1 := H _ _ hne h
  have hli : LinearIndependent ℝ (fun k => b (f k)) :=
    Matrix.linearIndependent_rows_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hf))
  have h2 := (Fintype.linearIndependent_iff.1 hli)
    (fun m => (if m = k then 1 else 0) + if m = l then 1 else 0) (by
      simp [add_smul, Finset.sum_add_distrib, h1]) k
  simp [hkl] at h2

theorem ae_generic {ρ : ι → J} {b : ι → κ → ℝ} (H : Opp ρ b) :
    ∀ᵐ r : J → ℝ, (∀ j, 0 < r j) → Generic b (r ∘ ρ) := by
  have key : ∀ (f : κ → ι) (i : ι), ∀ᵐ r : J → ℝ, (∀ j, 0 < r j) → (rowM b f).det ≠ 0 →
      dual b (r ∘ ρ) f ⬝ᵥ b i = (r ∘ ρ) i → i ∈ range f := by
    intro f i
    by_cases h1 : i ∈ range f
    · exact .of_forall fun _ _ _ _ => h1
    by_cases h2 : ∃ k, ρ (f k) = ρ i
    · obtain ⟨k, hk⟩ := h2
      refine .of_forall fun r hr hf h => ?_
      exfalso
      rw [H.neg (fun h' => h1 ⟨k, h'⟩) hk, dual_dot hf] at h
      have := hr (ρ i)
      simp only [Function.comp_apply, hk] at h
      linarith
    · push Not at h2
      classical
      let L : (J → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun r => solve b f (r ∘ ρ ∘ f) ⬝ᵥ b i - r (ρ i)
          map_add' := by
            intro r s
            have : (r + s) ∘ ρ ∘ f = r ∘ ρ ∘ f + s ∘ ρ ∘ f := rfl
            simp only [solve, this, mulVec_add, add_dotProduct, Pi.add_apply]; ring
          map_smul' := by
            intro c r
            have : (c • r) ∘ ρ ∘ f = c • (r ∘ ρ ∘ f) := rfl
            simp only [solve, this, mulVec_smul, smul_dotProduct, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]
            ring }
      have hL : LinearMap.ker L ≠ ⊤ := by
        intro h
        have h3 : L (Pi.single (ρ i) 1) = 0 := by
          rw [← LinearMap.mem_ker, h]; exact Submodule.mem_top
        have h4 : (Pi.single (ρ i) (1 : ℝ) : J → ℝ) ∘ ρ ∘ f = 0 := by
          ext k; simp [Pi.single_apply, h2 k]
        have h5 : L (Pi.single (ρ i) 1) = -1 := by
          change solve b f ((Pi.single (ρ i) (1 : ℝ) : J → ℝ) ∘ ρ ∘ f) ⬝ᵥ b i -
            (Pi.single (ρ i) (1 : ℝ) : J → ℝ) (ρ i) = -1
          rw [h4]; simp [solve]
        rw [h3] at h5; norm_num at h5
      have h0 := measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_submodule volume _ hL)
      refine h0.mono fun r hr _ _ h => absurd ?_ hr
      change solve b f (r ∘ ρ ∘ f) ⬝ᵥ b i - r (ρ i) = 0
      rw [← dual_eq_solve, h]; exact sub_self _
  have := ae_all_iff.2 fun f => ae_all_iff.2 (key f)
  exact this.mono fun r hr hpos f hf i h => hr f i hpos hf h

/-- Change of variables for the map `solve`. -/
theorem lintegral_solve {b : ι → κ → ℝ} {f : κ → ι} (hf : (rowM b f).det ≠ 0)
    {G : (κ → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t, G t = ENNReal.ofReal |(rowM b f).det| * ∫⁻ u, G (rowM b f *ᵥ u) := by
  have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi hf
  have hmeas : Measurable (rowM b f).mulVecLin :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have h2 : ∫⁻ u, G (rowM b f *ᵥ u) = ENNReal.ofReal |(rowM b f).det⁻¹| * ∫⁻ t, G t := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← h1, lintegral_map hG hmeas]
    rfl
  rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hf, abs_one,
    ENNReal.ofReal_one, one_mul]

/-- The weight `p s^(p-2)`. -/
noncomputable def wt' (p s : ℝ) : ℝ := if 0 < s then p * s ^ (p - 2) else 0

theorem dens_mul_inv {p s : ℝ} (hp : 0 < p) :
    dens p s * ENNReal.ofReal s⁻¹ =
      ENNReal.ofReal (wt' p s) * ENNReal.ofReal (Real.exp (-max s 0 ^ p)) := by
  by_cases h : 0 < s
  · rw [dens, wt', if_pos h, if_pos h, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), max_eq_left h.le]
    congr 1
    have : s ^ (p - 1) = s ^ (p - 2) * s := by
      rw [← Real.rpow_add_one h.ne']; congr 1; ring
    rw [this]; field_simp
  · simp [dens, wt', h]

open Classical in
theorem facet_integrand {p : ℝ} {ρ : ι → J} {b : ι → κ → ℝ} (H : Opp ρ b) {f : κ → ι}
    (hf : (rowM b f).det ≠ 0) (r : J → ℝ) :
    (∏ j, dens p (r j)) * (if Facet b (r ∘ ρ) f then
        ENNReal.ofReal (|(rowM b f).det| * ∏ k, ((r ∘ ρ) (f k))⁻¹) else 0) =
      ENNReal.ofReal |(rowM b f).det| *
        ((∏ k, dens p (r (ρ (f k))) * ENNReal.ofReal (r (ρ (f k)))⁻¹) *
          ∏ j : {j // j ∉ range (ρ ∘ f)}, dens p (r j) *
            if ∀ i, ρ i = j → solve b f (r ∘ ρ ∘ f) ⬝ᵥ b i ≤ r j then 1 else 0) := by
  have hg := H.injective hf
  rw [prod_split hg]
  by_cases hr : ∀ j, 0 < r j
  · have hiff : Facet b (r ∘ ρ) f ↔ ∀ j : {j // j ∉ range (ρ ∘ f)}, ∀ i, ρ i = j →
        solve b f (r ∘ ρ ∘ f) ⬝ᵥ b i ≤ r j := by
      constructor
      · rintro ⟨-, h⟩ j i hi
        have := h i
        rw [dual_eq_solve] at this
        rw [← hi]; exact this
      · refine fun h => ⟨hf, fun i => ?_⟩
        by_cases hi : ρ i ∈ range (ρ ∘ f)
        · obtain ⟨k, hk⟩ := hi
          by_cases hki : f k = i
          · rw [← hki, dual_dot hf]
          · rw [H.neg hki hk, dual_dot hf]
            have h1 := hr (ρ (f k))
            have h2 := hr (ρ i)
            simp only [Function.comp_apply]; linarith
        · rw [dual_eq_solve]; exact h ⟨ρ i, hi⟩ i rfl
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_zero]
    simp only [Finset.mem_univ, true_implies, Finset.prod_const_one, hiff]
    split_ifs
    · rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_prod_of_nonneg
        (f := fun k => ((r ∘ ρ) (f k))⁻¹) fun k _ => (inv_pos.2 (hr (ρ (f k)))).le]
      simp only [Function.comp_apply]
      ring
    · simp
  · push Not at hr
    obtain ⟨j, hj⟩ := hr
    have hj0 : dens p (r j) = 0 := if_neg (not_lt.2 hj)
    by_cases h : j ∈ range (ρ ∘ f)
    · obtain ⟨k, rfl⟩ := h
      rw [Finset.prod_eq_zero (f := fun k => dens p (r ((ρ ∘ f) k))) (Finset.mem_univ k) hj0,
        Finset.prod_eq_zero (f := fun k => dens p (r (ρ (f k))) * ENNReal.ofReal (r (ρ (f k)))⁻¹)
          (Finset.mem_univ k) (show dens p (r (ρ (f k))) * ENNReal.ofReal (r (ρ (f k)))⁻¹ = 0 by
          rw [show dens p (r (ρ (f k))) = 0 from hj0, zero_mul])]
      simp
    · rw [Finset.prod_eq_zero (Finset.mem_univ (⟨j, h⟩ : {j // j ∉ range (ρ ∘ f)})) hj0,
        Finset.prod_eq_zero (Finset.mem_univ (⟨j, h⟩ : {j // j ∉ range (ρ ∘ f)}))
          (by rw [hj0, zero_mul])]
      simp

theorem continuous_solve (b : ι → κ → ℝ) (f : κ → ι) : Continuous (solve b f) :=
  LinearMap.continuous_of_finiteDimensional (Matrix.toLin' (rowM b f)⁻¹)

open Classical in
theorem lintegral_facet {p : ℝ} (hp0 : 0 < p) {ρ : ι → J} {b : ι → κ → ℝ} (H : Opp ρ b)
    {f : κ → ι} (hf : (rowM b f).det ≠ 0) :
    ∫⁻ r : J → ℝ, (∏ j, dens p (r j)) * (if Facet b (r ∘ ρ) f then
        ENNReal.ofReal (|(rowM b f).det| * ∏ k, ((r ∘ ρ) (f k))⁻¹) else 0) =
      ENNReal.ofReal ((rowM b f).det ^ 2) *
        ∫⁻ u, (∏ k, ENNReal.ofReal (wt' p (u ⬝ᵥ b (f k)))) *
          ENNReal.ofReal (Real.exp (-hp p b u)) := by
  have hg := H.injective hf
  have hmd := measurable_dens p
  have hms : ∀ j : {j // j ∉ range (ρ ∘ f)}, MeasurableSet {r : J → ℝ |
      ∀ i, ρ i = j → solve b f (r ∘ ρ ∘ f) ⬝ᵥ b i ≤ r j} := by
    intro j
    refine IsClosed.measurableSet ?_
    simp only [setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
    refine isClosed_le ?_ (continuous_apply _)
    have h1 : Continuous fun r : J → ℝ => r ∘ ρ ∘ f :=
      continuous_pi fun k => continuous_apply _
    exact Continuous.dotProduct ((continuous_solve b f).comp h1) continuous_const
  have hdk : ∀ k, Measurable fun r : J → ℝ =>
      dens p (r (ρ (f k))) * ENNReal.ofReal (r (ρ (f k)))⁻¹ := fun k =>
    (hmd.comp (measurable_pi_apply _)).mul (measurable_pi_apply _).inv.ennreal_ofReal
  have hF : Measurable fun r : J → ℝ => ENNReal.ofReal |(rowM b f).det| *
        ((∏ k, dens p (r (ρ (f k))) * ENNReal.ofReal (r (ρ (f k)))⁻¹) *
          ∏ j : {j // j ∉ range (ρ ∘ f)}, dens p (r j) *
            if ∀ i, ρ i = j → solve b f (r ∘ ρ ∘ f) ⬝ᵥ b i ≤ r j then (1 : ℝ≥0∞) else 0) := by
    refine measurable_const.mul ((Finset.measurable_prod _ fun k _ => hdk k).mul
      (Finset.measurable_prod _ fun j _ => (hmd.comp (measurable_pi_apply _)).mul ?_))
    exact Measurable.ite (hms j) measurable_const measurable_const
  rw [lintegral_congr fun r => facet_integrand H hf r, lintegral_split hg hF]
  have inner : ∀ t : κ → ℝ, ∫⁻ y : {j // j ∉ range (ρ ∘ f)} → ℝ,
      (fun r : J → ℝ => ENNReal.ofReal |(rowM b f).det| *
        ((∏ k, dens p (r (ρ (f k))) * ENNReal.ofReal (r (ρ (f k)))⁻¹) *
          ∏ j : {j // j ∉ range (ρ ∘ f)}, dens p (r j) *
            if ∀ i, ρ i = j → solve b f (r ∘ ρ ∘ f) ⬝ᵥ b i ≤ r j then (1 : ℝ≥0∞) else 0))
        (glue (ρ ∘ f) t y) =
      ENNReal.ofReal |(rowM b f).det| * ((∏ k, dens p (t k) * ENNReal.ofReal (t k)⁻¹) *
        ∏ j : {j // j ∉ range (ρ ∘ f)},
          ENNReal.ofReal (Real.exp (-hpj p ρ b j (solve b f t)))) := by
    intro t
    have e1 : ∀ y k, glue (ρ ∘ f) t y (ρ (f k)) = t k := fun y k => glue_apply hg t y k
    have e2 : ∀ y, glue (ρ ∘ f) t y ∘ ρ ∘ f = t := fun y => funext fun k => e1 y k
    simp only [e1, e2, glue_off]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul]
    · rw [lintegral_pi_prod (fun (j : {j // j ∉ range (ρ ∘ f)}) s => dens p s *
        if ∀ i, ρ i = j → solve b f t ⬝ᵥ b i ≤ s then (1 : ℝ≥0∞) else 0)]
      · simp only [lintegral_dens_fibre hp0 H]
      · intro j
        refine hmd.mul (Measurable.ite ?_ measurable_const measurable_const)
        simp only [setOf_forall]
        exact .iInter fun i => .iInter fun _ => measurableSet_Ici
    · refine Finset.measurable_prod _ fun j _ => (hmd.comp (measurable_pi_apply _)).mul
        (Measurable.ite ?_ measurable_const measurable_const)
      simp only [setOf_forall]
      exact .iInter fun i => .iInter fun _ =>
        measurableSet_le measurable_const (measurable_pi_apply _)
  rw [lintegral_congr inner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_solve hf]
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul_abs_self, ← pow_two]
    congr 1
    refine lintegral_congr fun u => ?_
    have e3 : ∀ k, (rowM b f *ᵥ u) k = u ⬝ᵥ b (f k) := fun k => dotProduct_comm _ _
    simp only [e3, solve_mulVec hf, dens_mul_inv hp0]
    by_cases hu : ∀ k, 0 < u ⬝ᵥ b (f k)
    · rw [Finset.prod_mul_distrib, mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => (Real.exp_pos _).le,
        ← ENNReal.ofReal_prod_of_nonneg fun k _ => (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => (Real.exp_pos _).le),
        ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
      congr 2
      rw [← sum_hpj p ρ b u, sum_split hg, Finset.sum_neg_distrib, Finset.sum_neg_distrib, neg_add]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [max_eq_left (hu k).le]
      exact (hpj_eq hp0 H (hu k)).symm
    · push Not at hu
      obtain ⟨k, hk⟩ := hu
      have h0 : ENNReal.ofReal (wt' p (u ⬝ᵥ b (f k))) = 0 := by
        rw [wt', if_neg (not_lt.2 hk), ENNReal.ofReal_zero]
      rw [Finset.prod_eq_zero (f := fun k => ENNReal.ofReal (wt' p (u ⬝ᵥ b (f k))))
          (Finset.mem_univ k) h0,
        Finset.prod_eq_zero (f := fun k => ENNReal.ofReal (wt' p (u ⬝ᵥ b (f k))) *
          ENNReal.ofReal (Real.exp (-max (u ⬝ᵥ b (f k)) 0 ^ p)))
          (Finset.mem_univ k) (by rw [h0, zero_mul])]
      simp
  · refine (Finset.measurable_prod _ fun k _ => ?_).mul (Finset.measurable_prod _ fun j _ => ?_)
    · exact (hmd.comp (measurable_pi_apply _)).mul (measurable_pi_apply _).inv.ennreal_ofReal
    · have : Measurable (hpj p ρ b (j : J)) := by
        unfold hpj
        refine Finset.measurable_sum _ fun i _ => ?_
        split_ifs
        · have : Measurable fun u : κ → ℝ => u ⬝ᵥ b i :=
            (Continuous.dotProduct continuous_id continuous_const).measurable
          exact (this.max measurable_const).pow_const p
        · exact measurable_const
      exact (this.comp (continuous_solve b f).measurable).neg.exp.ennreal_ofReal

end LpZonoid

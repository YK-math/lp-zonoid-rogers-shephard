module

public import LpZonoid.Gradient

@[expose] public section

/-!
# The volume of the `ℓ_q` body
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal Pointwise

namespace LpZonoid

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

theorem det_hess_nonneg [DecidableEq κ] {p : ℝ} (hp : 1 < p) (b : ι → κ → ℝ) (u : κ → ℝ) :
    0 ≤ (hess p b u).det := by
  classical
  have h := det_sum_vecMulVec (fun i => wt p (u ⬝ᵥ b i)) b
  have h2 : 0 ≤ ((Fintype.card κ).factorial : ℝ) * (hess p b u).det := by
    rw [hess, h]
    exact Finset.sum_nonneg fun f _ => mul_nonneg (sq_nonneg _)
      (Finset.prod_nonneg fun k _ => wt_nonneg hp _)
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h2

theorem young_body {p q t : ℝ} (hpq : p.HolderConjugate q) {b : ι → κ → ℝ} {x : κ → ℝ}
    (hx : x ∈ lqBody q t b) (u : κ → ℝ) : u ⬝ᵥ x ≤ t / q + hp p b u / p := by
  obtain ⟨c, hc, hct, rfl⟩ := hx
  have h1 : u ⬝ᵥ ∑ i, c i • b i ≤ ∑ i, (c i ^ q / q + max (u ⬝ᵥ b i) 0 ^ p / p) := by
    rw [dotProduct_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (hc i)).trans
      (Real.young_inequality_of_nonneg (hc i) (le_max_right _ _) hpq.symm)
  refine h1.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hp]
  have := hpq.symm.pos
  gcongr

theorem hp_nonneg (p : ℝ) (b : ι → κ → ℝ) (u : κ → ℝ) : 0 ≤ hp p b u :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (le_max_right _ _) _

theorem grad_dot_self {p : ℝ} (hp1 : 1 < p) (b : ι → κ → ℝ) (u : κ → ℝ) :
    u ⬝ᵥ grad p b u = hp p b u := by
  rw [grad_dot, hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (u ⬝ᵥ b i) 0 with h | h
  · rw [max_eq_right h, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
  · rw [max_eq_left h]
    rcases h.eq_or_lt with h | h
    · rw [← h, mul_zero, Real.zero_rpow (by linarith)]
    · conv_rhs => rw [show p = p - 1 + 1 by ring, Real.rpow_add h, Real.rpow_one]

theorem grad_mem {p q t : ℝ} (hpq : p.HolderConjugate q) (b : ι → κ → ℝ) {u : κ → ℝ}
    (hu : hp p b u ≤ t) : grad p b u ∈ lqBody q t b := by
  refine ⟨fun i => max (u ⬝ᵥ b i) 0 ^ (p - 1), fun i => Real.rpow_nonneg (le_max_right _ _) _,
    ?_, rfl⟩
  refine le_trans (le_of_eq ?_) hu
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.rpow_mul (le_max_right _ _), hpq.sub_one_mul_conj]

theorem continuous_hp {p : ℝ} (hp1 : 1 < p) (b : ι → κ → ℝ) : Continuous (hp p b) := by
  unfold hp
  refine continuous_finsetSum _ fun i _ => ?_
  exact (((dotL (b i)).continuous.max continuous_const)).rpow_const
    fun _ => Or.inr (by linarith)

theorem norm_sq_le_dot (u : κ → ℝ) : ‖u‖ ^ 2 ≤ u ⬝ᵥ u := by
  have h0 : 0 ≤ u ⬝ᵥ u := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have : ‖u‖ ≤ √(u ⬝ᵥ u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun i => u i * u i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  calc ‖u‖ ^ 2 ≤ √(u ⬝ᵥ u) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt h0

/-- Every interior point is a value of the gradient. -/
theorem exists_grad_eq {p q t : ℝ} (hpq : p.HolderConjugate q) (b : ι → κ → ℝ) {x : κ → ℝ}
    (hx : x ∈ interior (lqBody q t b)) : ∃ u, hp p b u ≤ t ∧ grad p b u = x := by
  have hp1 := hpq.lt
  have hp0 : 0 < p := by linarith
  have hq0 := hpq.symm.pos
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hlow : ∀ u : κ → ℝ, δ / 2 * ‖u‖ - t / q ≤ hp p b u / p - u ⬝ᵥ x := by
    intro u
    by_cases hu : ‖u‖ = 0
    · have hu' : u = 0 := norm_eq_zero.1 hu
      have := young_body hpq (interior_subset hx) u
      rw [hu]; linarith
    have hu' : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
    have hy : x + (δ / 2 / ‖u‖) • u ∈ lqBody q t b := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), div_mul_cancel₀ _ hu]
      linarith
    have h1 := young_body hpq hy u
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
    have h2 : δ / 2 * ‖u‖ ≤ δ / 2 / ‖u‖ * (u ⬝ᵥ u) := by
      calc δ / 2 * ‖u‖ = δ / 2 / ‖u‖ * ‖u‖ ^ 2 := by field_simp
        _ ≤ _ := by gcongr; exact norm_sq_le_dot u
    linarith
  have hcont : Continuous fun u : κ → ℝ => hp p b u / p - u ⬝ᵥ x :=
    ((continuous_hp hp1 b).div_const p).sub (dotL x).continuous
  have htend : Tendsto (fun u : κ → ℝ => hp p b u / p - u ⬝ᵥ x) (cocompact _) atTop := by
    refine tendsto_atTop_mono hlow ?_
    refine tendsto_atTop_add_const_right _ _ ?_
    exact (tendsto_norm_cocompact_atTop).const_mul_atTop (by positivity)
  obtain ⟨u, hu⟩ := hcont.exists_forall_le htend
  have hder : HasFDerivAt (fun u : κ → ℝ => hp p b u / p - u ⬝ᵥ x)
      (dotL (grad p b u) - dotL x) u := by
    refine HasFDerivAt.sub ?_ (dotL x).hasFDerivAt
    have h : ∀ i ∈ Finset.univ, HasFDerivAt (fun u : κ → ℝ => max (u ⬝ᵥ b i) 0 ^ p)
        ((p * max (u ⬝ᵥ b i) 0 ^ (p - 1)) • dotL (b i)) u := fun i _ =>
      (hasDerivAt_pos_rpow hp1 _).comp_hasFDerivAt u (dotL (b i)).hasFDerivAt
    have h2 := (HasFDerivAt.fun_sum h).const_mul (p⁻¹)
    have e : (fun u : κ → ℝ => hp p b u / p) =
        fun u : κ → ℝ => p⁻¹ * ∑ i, max (u ⬝ᵥ b i) 0 ^ p := by
      ext u; rw [hp, div_eq_inv_mul]
    rw [e]
    convert h2 using 1
    refine ContinuousLinearMap.ext fun v => ?_
    have e2 : (p⁻¹ • ∑ i, (p * max (u ⬝ᵥ b i) 0 ^ (p - 1)) • dotL (b i)) v =
        p⁻¹ * ∑ i, (p * max (u ⬝ᵥ b i) 0 ^ (p - 1)) * (v ⬝ᵥ b i) := by simp
    rw [e2, dotL_apply, grad_dot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hmin : IsLocalMin (fun u : κ → ℝ => hp p b u / p - u ⬝ᵥ x) u := .of_forall hu
  have hz := hmin.hasFDerivAt_eq_zero hder
  have hg : grad p b u = x := by
    have h3 : (grad p b u - x) ⬝ᵥ grad p b u - (grad p b u - x) ⬝ᵥ x = 0 :=
      congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ => L (grad p b u - x)) hz
    rw [← dotProduct_sub] at h3
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h3)
  refine ⟨u, ?_, hg⟩
  have h4 := young_body hpq (interior_subset hx) u
  rw [← hg, grad_dot_self hp1] at h4
  have h5 := hpq.inv_add_inv_eq_one
  have h6 : hp p b u * q⁻¹ ≤ t * q⁻¹ := by
    have : hp p b u * q⁻¹ = hp p b u - hp p b u / p := by
      rw [show q⁻¹ = 1 - p⁻¹ by linarith]; ring
    rw [this, ← div_eq_mul_inv]; linarith
  exact le_of_mul_le_mul_right h6 (by positivity)

theorem convex_lqBody {q : ℝ} (hq : 1 ≤ q) (t : ℝ) (b : ι → κ → ℝ) : Convex ℝ (lqBody q t b) := by
  rintro _ ⟨c, hc, hct, rfl⟩ _ ⟨d, hd, hdt, rfl⟩ r s hr hs hrs
  refine ⟨fun i => r * c i + s * d i, fun i => ?_, ?_, ?_⟩
  · have := hc i; have := hd i; positivity
  · calc ∑ i, (r * c i + s * d i) ^ q ≤ ∑ i, (r * c i ^ q + s * d i ^ q) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa using (convexOn_rpow hq).2 (hc i) (hd i) hr hs hrs
      _ = r * ∑ i, c i ^ q + s * ∑ i, d i ^ q := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ r * t + s * t := by gcongr
      _ = t := by rw [← add_mul, hrs, one_mul]
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

theorem volume_reg_compl (b : ι → κ → ℝ) : volume (reg b)ᶜ = 0 := by
  have : (reg b)ᶜ ⊆ ⋃ i ∈ {i | b i ≠ 0}, (LinearMap.ker (dotL (b i)).toLinearMap : Set (κ → ℝ)) := by
    intro u hu
    simp only [reg, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hu
    obtain ⟨i, hi, hui⟩ := hu
    simp only [mem_iUnion]
    exact ⟨i, hi, by simpa using hui⟩
  refine measure_mono_null this ((measure_biUnion_null_iff (Set.toFinite _).countable).2 ?_)
  intro i hi
  refine Measure.addHaar_submodule volume _ fun h => hi ?_
  have : b i ∈ LinearMap.ker (dotL (b i)).toLinearMap := by rw [h]; trivial
  exact dotProduct_self_eq_zero.1 (by simpa using this)

theorem measurable_det_hess [DecidableEq κ] (p : ℝ) (b : ι → κ → ℝ) :
    Measurable fun u => (hess p b u).det := by
  have hw : Measurable (wt p) :=
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have he : ∀ k l, Measurable fun u => hess p b u k l := by
    intro k l
    simp only [hess, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun i _ =>
      (hw.comp (dotL (b i)).continuous.measurable).mul_const _
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun k _ => he _ _).const_mul _

/-- The volume of the `ℓ_q` body is the integral of the Hessian determinant. -/
theorem volume_lqBody [DecidableEq κ] {p q t : ℝ} (hpq : p.HolderConjugate q)
    (b : ι → κ → ℝ) :
    volume (lqBody q t b) = ∫⁻ u in {u | hp p b u ≤ t}, ENNReal.ofReal (hess p b u).det := by
  have hp1 := hpq.lt
  have hmd := measurable_det_hess p b
  have hmr : MeasurableSet (reg b) := (isOpen_reg b).measurableSet
  have hmt : MeasurableSet {u | hp p b u ≤ t} :=
    (isClosed_le (continuous_hp hp1 b) continuous_const).measurableSet
  set A : Set (κ → ℝ) := {u | hp p b u ≤ t} ∩ (reg b ∩ {u | (hess p b u).det ≠ 0}) with hA
  have hmA : MeasurableSet A := hmt.inter (hmr.inter (hmd (measurableSet_singleton 0).compl))
  have h1 : ∫⁻ u in {u | hp p b u ≤ t}, ENNReal.ofReal (hess p b u).det =
      ∫⁻ u in A, ENNReal.ofReal |(hess p b u).det| := by
    rw [← lintegral_indicator hmt, ← lintegral_indicator hmA]
    refine lintegral_congr_ae ?_
    have : ∀ᵐ u, u ∈ reg b := by
      rw [ae_iff]; exact volume_reg_compl b
    filter_upwards [this] with u hu
    by_cases h : hp p b u ≤ t
    · rw [indicator_of_mem (show u ∈ {u | hp p b u ≤ t} from h)]
      by_cases hd : (hess p b u).det = 0
      · rw [indicator_of_notMem (fun h' : u ∈ A => h'.2.2 hd), hd]; simp
      · rw [indicator_of_mem (show u ∈ A from ⟨h, hu, hd⟩), abs_of_nonneg (det_hess_nonneg hp1 b u)]
    · rw [indicator_of_notMem (show u ∉ {u | hp p b u ≤ t} from h),
        indicator_of_notMem (fun h' : u ∈ A => h h'.1)]
  have h2 : volume (grad p b '' A) = ∫⁻ u in A, ENNReal.ofReal |(hess p b u).det| := by
    have := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmA
      (fun u hu => (hasFDerivAt_grad hp1 hu.2.1).hasFDerivWithinAt)
      ((injOn_grad hp1 b).mono fun u hu => hu.2.2) (fun _ => 1)
    simpa [ContinuousLinearMap.det, LinearMap.det_toLin'] using this
  rw [h1, ← h2]
  refine le_antisymm ?_ (measure_mono ?_)
  · have hN : volume (grad p b '' (reg b ∩ {u | (hess p b u).det = 0})) = 0 := by
      refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (fun u hu => (hasFDerivAt_grad hp1 hu.1).hasFDerivWithinAt) ?_
      intro u hu
      simpa [ContinuousLinearMap.det, LinearMap.det_toLin'] using hu.2
    have hcov : lqBody q t b ⊆ grad p b '' A ∪ (grad p b '' (reg b)ᶜ ∪
        (grad p b '' (reg b ∩ {u | (hess p b u).det = 0}) ∪ frontier (lqBody q t b))) := by
      intro x hx
      by_cases hi : x ∈ interior (lqBody q t b)
      · obtain ⟨u, hu, rfl⟩ := exists_grad_eq hpq b hi
        by_cases hr : u ∈ reg b
        · by_cases hd : (hess p b u).det = 0
          · exact Or.inr (Or.inr (Or.inl ⟨u, ⟨hr, hd⟩, rfl⟩))
          · exact Or.inl ⟨u, ⟨hu, hr, hd⟩, rfl⟩
        · exact Or.inr (Or.inl ⟨u, hr, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨subset_closure hx, hi⟩))
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    have hz : volume (grad p b '' (reg b)ᶜ ∪
        (grad p b '' (reg b ∩ {u | (hess p b u).det = 0}) ∪ frontier (lqBody q t b))) = 0 := by
      simp only [measure_union_null_iff]
      exact ⟨volume_image_sing hp1 b, hN, (convex_lqBody hpq.symm.lt.le t b).addHaar_frontier volume⟩
    rw [hz, add_zero]
  · rintro _ ⟨u, hu, rfl⟩
    exact grad_mem hpq b hu.1

theorem lqBody_smul {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (b : ι → κ → ℝ) :
    lqBody q t b = t ^ q⁻¹ • lqBody q 1 b := by
  have hT : 0 < t ^ q⁻¹ := Real.rpow_pos_of_pos ht _
  have hTq : (t ^ q⁻¹) ^ q = t := by rw [← Real.rpow_mul ht.le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  ext x
  constructor
  · rintro ⟨c, hc, hct, rfl⟩
    refine ⟨∑ i, ((t ^ q⁻¹)⁻¹ * c i) • b i, ⟨_, fun i => mul_nonneg (by positivity) (hc i), ?_, rfl⟩, ?_⟩
    · simp_rw [fun i => Real.mul_rpow (inv_nonneg.2 hT.le) (hc i) (z := q)]
      rw [← Finset.mul_sum, Real.inv_rpow hT.le, hTq, inv_mul_le_iff₀ ht, mul_one]
      exact hct
    · simp only [Finset.smul_sum, smul_smul, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  · rintro ⟨_, ⟨c, hc, hct, rfl⟩, rfl⟩
    refine ⟨fun i => t ^ q⁻¹ * c i, fun i => mul_nonneg hT.le (hc i), ?_, ?_⟩
    · simp_rw [fun i => Real.mul_rpow hT.le (hc i) (z := q)]
      rw [← Finset.mul_sum, hTq]
      exact mul_le_of_le_one_right ht.le hct
    · simp only [Finset.smul_sum, smul_smul]

/-- The constant `Γ (1 + n / q)` as an integral. -/
noncomputable def gam (q : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal ((t ^ q⁻¹) ^ n)

theorem lintegral_exp_Ici (h : ℝ) :
    ∫⁻ t in Ici h, ENNReal.ofReal (Real.exp (-t)) = ENNReal.ofReal (Real.exp (-h)) := by
  rw [← restrict_Ioi_eq_restrict_Ici, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_neg_Ioi h) (.of_forall fun t => (Real.exp_pos _).le), integral_exp_neg_Ioi]

theorem gam_mul_volume [DecidableEq κ] {p q : ℝ} (hpq : p.HolderConjugate q) (b : ι → κ → ℝ) :
    gam q (Fintype.card κ) * volume (lqBody q 1 b) =
      ∫⁻ u, ENNReal.ofReal (Real.exp (-hp p b u)) * ENNReal.ofReal (hess p b u).det := by
  have hp1 := hpq.lt
  have hmd := (measurable_det_hess p b).ennreal_ofReal
  have hch := continuous_hp hp1 b
  have hmS : MeasurableSet {z : (κ → ℝ) × ℝ | hp p b z.1 ≤ z.2} :=
    (isClosed_le (hch.comp continuous_fst) continuous_snd).measurableSet
  have hF : Measurable (Function.uncurry fun (u : κ → ℝ) (t : ℝ) =>
      {z : (κ → ℝ) × ℝ | hp p b z.1 ≤ z.2}.indicator
        (fun z => ENNReal.ofReal (Real.exp (-z.2)) * ENNReal.ofReal (hess p b z.1).det) (u, t)) :=
    Measurable.indicator (f := fun z : (κ → ℝ) × ℝ =>
      ENNReal.ofReal (Real.exp (-z.2)) * ENNReal.ofReal (hess p b z.1).det)
      ((by fun_prop : Measurable fun z : (κ → ℝ) × ℝ => ENNReal.ofReal (Real.exp (-z.2))).mul
        (hmd.comp measurable_fst)) hmS
  have h1 : ∀ u, ENNReal.ofReal (Real.exp (-hp p b u)) * ENNReal.ofReal (hess p b u).det =
      ∫⁻ t in Ioi (0 : ℝ), {z : (κ → ℝ) × ℝ | hp p b z.1 ≤ z.2}.indicator
        (fun z => ENNReal.ofReal (Real.exp (-z.2)) * ENNReal.ofReal (hess p b z.1).det) (u, t) := by
    intro u
    rw [restrict_Ioi_eq_restrict_Ici, ← lintegral_exp_Ici, ← lintegral_mul_const _ (by fun_prop),
      ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases ht : hp p b u ≤ t
    · have ht0 : 0 ≤ t := (hp_nonneg p b u).trans ht
      simp only [indicator, mem_Ici, ht, ht0, mem_ofPred_eq, ite_true]
    · simp only [indicator, mem_Ici, ht, mem_ofPred_eq, ite_false, ite_self]
  simp_rw [h1]
  rw [lintegral_lintegral_swap hF.aemeasurable, gam, ← lintegral_mul_const _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  have hmt : MeasurableSet {u | hp p b u ≤ t} := (isClosed_le hch continuous_const).measurableSet
  have e : ∀ u : κ → ℝ, {z : (κ → ℝ) × ℝ | hp p b z.1 ≤ z.2}.indicator
        (fun z => ENNReal.ofReal (Real.exp (-z.2)) * ENNReal.ofReal (hess p b z.1).det) (u, t) =
      {u | hp p b u ≤ t}.indicator
        (fun u => ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (hess p b u).det) u := by
    intro u; rfl
  simp_rw [e]
  rw [lintegral_indicator hmt, lintegral_const_mul _ hmd, ← volume_lqBody hpq,
    lqBody_smul hpq.symm.pos ht', Measure.addHaar_smul_of_nonneg _ (Real.rpow_nonneg ht'.le _),
    mul_assoc]
  simp

end LpZonoid

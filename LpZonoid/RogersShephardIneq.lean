module

public import LpZonoid.RogersShephard

@[expose] public section

/-!
# The Rogers--Shephard inequality: conclusion
-/

open MeasureTheory Set Module Filter Topology
open scoped ENNReal Pointwise NNReal

namespace LpZonoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

local notation "dimE" => finrank ℝ E

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem zero_mem_symHull {K : Set E} (h0 : (0 : E) ∈ K) : (0 : E) ∈ symHull K :=
  ⟨0, by simp, 0, h0, 0, h0, by simp⟩

/-- The fibre volume of the body. -/
noncomputable def fib (K : Set E) (x : E) : ℝ≥0∞ := (μ.prod volume) (Prod.mk x ⁻¹' body K)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem smul_inter_smul {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ K) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : s • K ∩ t • K = min s t • K := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a • K ⊆ b • K := by
    rintro a b ha hab _ ⟨x, hx, rfl⟩
    rcases ha.eq_or_lt with rfl | ha
    · exact ⟨0, h0, by simp⟩
    have hb : 0 < b := ha.trans_le hab
    refine ⟨(a / b) • x, hK.smul_mem_of_zero_mem h0 hx ⟨by positivity, (div_le_one hb).2 hab⟩, ?_⟩
    simp only [smul_smul]; congr 1; field_simp
  rcases le_total s t with h | h
  · rw [min_eq_left h, inter_eq_left]; exact key hs h
  · rw [min_eq_right h, inter_eq_right]; exact key ht h

theorem lintegral_min_pow (n : ℕ) :
    ∫⁻ θ in Icc (0 : ℝ) 1, ENNReal.ofReal (min (1 - θ) θ ^ n) =
      ENNReal.ofReal (1 / (2 ^ n * (n + 1))) := by
  have hi : Continuous fun θ : ℝ => min (1 - θ) θ ^ n := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.integrableOn_Icc)]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
        (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)]
    have e1 : ∫ θ in (0 : ℝ)..1 / 2, min (1 - θ) θ ^ n = ∫ θ in (0 : ℝ)..1 / 2, θ ^ n := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le (by norm_num)] at hθ
      rw [min_eq_right (by linarith [hθ.2])]
    have e2 : ∫ θ in (1 / 2 : ℝ)..1, min (1 - θ) θ ^ n = ∫ θ in (1 / 2 : ℝ)..1, (1 - θ) ^ n := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le (by norm_num)] at hθ
      rw [min_eq_left (by linarith [hθ.1])]
    rw [e1, e2, intervalIntegral.integral_comp_sub_left (fun x => x ^ n) 1, integral_pow,
      integral_pow]
    have h2 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    have h3 : ((1 : ℝ) / 2) ^ (n + 1) * 2 ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    have h4 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [h2, sub_self, zero_pow (Nat.succ_ne_zero n), sub_zero, ← add_div, ← two_mul,
      div_eq_div_iff (by positivity) (by positivity)]
    rw [h4] at h3
    linear_combination ((n : ℝ) + 1) * h3
  · refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun θ hθ => ?_)
    exact pow_nonneg (le_min (by linarith [hθ.2]) hθ.1) n

theorem fib_zero {K : Set E} (hc : IsCompact K) (hK : Convex ℝ K) (h0 : (0 : E) ∈ K) :
    fib μ K 0 = μ K * ENNReal.ofReal (1 / (2 ^ dimE * (dimE + 1))) := by
  have hm : MeasurableSet (Prod.mk (0 : E) ⁻¹' body K) :=
    measurable_prodMk_left (isCompact_body hc).measurableSet
  rw [fib, Measure.prod_apply_symm hm, ← lintegral_min_pow, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun θ => ?_
  by_cases hθ : θ ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hθ, mul_comm, ← Measure.addHaar_smul_of_nonneg μ
      (le_min (by linarith [hθ.2]) hθ.1), ← smul_inter_smul hK h0 (by linarith [hθ.2]) hθ.1]
    congr 1; ext y; simp [mem_body, hθ.1, hθ.2]
  · rw [indicator_of_notMem hθ]
    have : (fun y : E => (y, θ)) ⁻¹' (Prod.mk (0 : E) ⁻¹' body K) = ∅ := by
      ext x; simp only [mem_preimage, mem_body, mem_empty_iff_false, iff_false]
      exact fun h => hθ h.1
    simp [this]

theorem fib_lower {K : Set E} (hK : Convex ℝ K) {x : E}
    (hx : x ∈ symHull K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ENNReal.ofReal ((1 - t) ^ (dimE + 1)) * fib μ K 0 ≤ fib μ K (t • x) := by
  obtain ⟨θ, hθ, a, ha, b, hb, rfl⟩ := hx
  have h1 : ((1 - θ) • a - θ • b, ((1 - θ) • a, θ)) ∈ body K :=
    ⟨((a, b), θ), ⟨⟨ha, hb⟩, hθ⟩, rfl⟩
  have hd : finrank ℝ (E × ℝ) = dimE + 1 := by simp
  rw [fib, fib, ← hd, ← Measure.addHaar_smul_of_nonneg _ (by linarith : (0 : ℝ) ≤ 1 - t),
    ← measure_preimage_add (μ.prod (volume : Measure ℝ)) (-(t • ((1 - θ) • a, θ)))]
  refine measure_mono ?_
  rintro p ⟨⟨y₀, θ₀⟩, h0, hp⟩
  have := fibre_shrink hK ht0 ht1 h0 h1
  have hp' : p = ((1 - t) • y₀ + t • (1 - θ) • a, (1 - t) * θ₀ + t * θ) := by
    simp only at hp
    rw [eq_neg_add_iff_add_eq] at hp
    rw [← hp, add_comm]; rfl
  rw [mem_preimage, hp']; exact this

theorem lintegral_layer (n : ℕ) {g : ℝ} (hg1 : g ≤ 1) :
    ∫⁻ s in Icc g 1, ENNReal.ofReal ((n + 1) * (1 - s) ^ n) = ENNReal.ofReal ((1 - g) ^ (n + 1)) := by
  have hi : Continuous fun s : ℝ => (n + 1) * (1 - s) ^ n := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.integrableOn_Icc)]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hg1,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ n) 1, integral_pow]
    field_simp
    simp
  · refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun s hs => ?_)
    have : 0 ≤ 1 - s := by linarith [hs.2]
    positivity

/-- Layer cake form of `fib_lower`. -/
theorem fib_layer {K : Set E} (hc : IsCompact K) (hK : Convex ℝ K) (h0 : (0 : E) ∈ K) (z : E) :
    fib μ K 0 * ∫⁻ s in Icc (0 : ℝ) 1, (s • symHull K).indicator
      (fun _ => ENNReal.ofReal ((dimE + 1) * (1 - s) ^ dimE)) z ≤ fib μ K z := by
  set A : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | z ∈ s • symHull K} with hA
  rcases A.eq_empty_or_nonempty with he | hne
  · have : ∫⁻ s in Icc (0 : ℝ) 1, (s • symHull K).indicator
      (fun _ => ENNReal.ofReal ((dimE + 1) * (1 - s) ^ dimE)) z = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Icc]
      · simp
      · intro s hs
        refine indicator_of_notMem (fun h => ?_) _
        have : s ∈ A := ⟨hs, h⟩
        simp [he] at this
    simp [this]
  have hb : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
  set g := sInf A
  have hg0 : 0 ≤ g := le_csInf hne fun s hs => hs.1.1
  have hg1 : g ≤ 1 := let ⟨s, hs⟩ := hne; (csInf_le hb hs).trans hs.1.2
  have h1 : ∫⁻ s in Icc (0 : ℝ) 1, (s • symHull K).indicator
      (fun _ => ENNReal.ofReal ((dimE + 1) * (1 - s) ^ dimE)) z ≤
      ENNReal.ofReal ((1 - g) ^ (dimE + 1)) := by
    rw [← lintegral_layer _ hg1, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hs]
      by_cases hz : z ∈ s • symHull K
      · rw [indicator_of_mem hz, indicator_of_mem (show s ∈ Icc g 1 from ⟨csInf_le hb ⟨hs, hz⟩, hs.2⟩)]
      · rw [indicator_of_notMem hz]; exact zero_le
    · rw [indicator_of_notMem hs]; exact zero_le
  refine (mul_le_mul_right h1 _).trans ?_
  obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sInf hne hb
  have hlim : Tendsto (fun k => fib μ K 0 * ENNReal.ofReal ((1 - u k) ^ (dimE + 1))) atTop
      (𝓝 (fib μ K 0 * ENNReal.ofReal ((1 - g) ^ (dimE + 1)))) := by
    by_cases h : fib μ K 0 = 0
    · simp [h]
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ?_)
    · exact ENNReal.tendsto_ofReal ((tendsto_const_nhds.sub hu).pow _)
    · rw [fib_zero μ hc hK h0]
      exact ENNReal.mul_ne_top hc.measure_lt_top.ne ENNReal.ofReal_ne_top
  refine le_of_tendsto hlim (.of_forall fun k => ?_)
  obtain ⟨hk, x, hx, hxz⟩ := huA k
  simp only at hxz
  rw [mul_comm, ← hxz]
  exact fib_lower μ hK hx hk.1 hk.2

theorem measure_symHull_eq_zero {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ K)
    (h : μ K = 0) : μ (symHull K) = 0 := by
  have h1 : interior K = ∅ := by
    by_contra hne
    exact ((isOpen_interior.measure_pos μ (ne_empty_iff_nonempty.1 hne)).trans_le
      (measure_mono interior_subset)).ne' h
  have h2 : affineSpan ℝ K ≠ ⊤ := by
    rw [Ne, ← hK.interior_nonempty_iff_affineSpan_eq_top, h1]; simp
  refine measure_mono_null ?_ (Measure.addHaar_affineSubspace μ _ h2)
  rintro _ ⟨θ, hθ, a, ha, b, hb, rfl⟩
  have m0 := subset_affineSpan ℝ K h0
  have ma := subset_affineSpan ℝ K ha
  have mb := subset_affineSpan ℝ K hb
  have e := (affineSpan ℝ K).smul_vsub_vadd_mem (1 - θ) ma m0 m0
  have := (affineSpan ℝ K).smul_vsub_vadd_mem (-θ) mb m0 e
  simp only [vsub_eq_sub, vadd_eq_add, sub_zero, add_zero] at this
  have e2 : (1 - θ) • a - θ • b = -θ • b + (1 - θ) • a := by module
  rw [e2]; exact this

/-- The Rogers--Shephard inequality for `conv (K ∪ -K)`. -/
theorem measure_symHull_le {K : Set E} (hc : IsCompact K) (hK : Convex ℝ K) (h0 : (0 : E) ∈ K) :
    μ (symHull K) ≤ 2 ^ dimE * μ K := by
  by_cases hz : μ K = 0
  · simp [measure_symHull_eq_zero μ hK h0 hz]
  have hf : μ K ≠ ∞ := hc.measure_lt_top.ne
  have hM := isCompact_symHull hc
  have hmeas : MeasurableSet {p : E × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 ∈ p.2 • symHull K} := by
    have : {p : E × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 ∈ p.2 • symHull K} =
        (fun p : E × ℝ => (p.2 • p.1, p.2)) '' (symHull K ×ˢ Icc (0 : ℝ) 1) := by
      ext ⟨x, s⟩
      constructor
      · rintro ⟨hs, y, hy, hyx⟩
        exact ⟨(y, s), ⟨hy, hs⟩, Prod.ext hyx rfl⟩
      · rintro ⟨⟨y, s'⟩, ⟨hy, hs⟩, h⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, rfl⟩ := h
        exact ⟨hs, y, hy, h1⟩
    rw [this]
    exact ((hM.prod isCompact_Icc).image (by fun_prop)).measurableSet
  have e1 : ∫⁻ z, fib μ K z ∂μ = μ K * μ K * beta (dimE) := by
    rw [← volume_body μ hc, Measure.prod_apply (isCompact_body hc).measurableSet]; rfl
  have e2 : ∫⁻ z, (∫⁻ s in Icc (0 : ℝ) 1, (s • symHull K).indicator
      (fun _ => ENNReal.ofReal ((dimE + 1) * (1 - s) ^ dimE)) z) ∂μ =
      ENNReal.ofReal (dimE + 1) * beta (dimE) * μ (symHull K) := by
    have : ∀ z, (∫⁻ s in Icc (0 : ℝ) 1, (s • symHull K).indicator
      (fun _ => ENNReal.ofReal ((dimE + 1) * (1 - s) ^ dimE)) z) =
      ∫⁻ s, {p : E × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 ∈ p.2 • symHull K}.indicator
        (fun p => ENNReal.ofReal ((dimE + 1) * (1 - p.2) ^ dimE)) (z, s) := by
      intro z
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun s => ?_
      by_cases h1 : s ∈ Icc (0 : ℝ) 1 <;> by_cases h2 : z ∈ s • symHull K <;>
        simp only [indicator, h1, h2, mem_ofPred_eq, ite_true, ite_false, and_self, and_false,
          false_and]
    simp_rw [this]
    have hF : Measurable (Function.uncurry fun (z : E) (s : ℝ) =>
        {p : E × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 ∈ p.2 • symHull K}.indicator
        (fun p => ENNReal.ofReal ((dimE + 1) * (1 - p.2) ^ dimE)) (z, s)) :=
      Measurable.indicator (f := fun p : E × ℝ =>
        ENNReal.ofReal ((dimE + 1) * (1 - p.2) ^ dimE)) (by fun_prop) hmeas
    rw [lintegral_lintegral_swap hF.aemeasurable, beta,
      ← lintegral_const_mul _ (by fun_prop), ← lintegral_mul_const _ (by fun_prop),
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hs]
      have : ∀ z : E, {p : E × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 ∈ p.2 • symHull K}.indicator
        (fun p => ENNReal.ofReal ((dimE + 1) * (1 - p.2) ^ dimE)) (z, s) =
        (s • symHull K).indicator
          (fun _ => ENNReal.ofReal ((dimE + 1) * (1 - s) ^ dimE)) z := by
        intro z
        by_cases h2 : z ∈ s • symHull K <;>
          simp only [indicator, hs, h2, mem_ofPred_eq, ite_true, ite_false, and_self, and_false]
      simp_rw [this]
      rw [lintegral_indicator (hM.smul s).measurableSet, setLIntegral_const,
        Measure.addHaar_smul_of_nonneg μ hs.1, ENNReal.ofReal_mul (by positivity)]
      ring
    · rw [indicator_of_notMem hs]
      simp [indicator, hs]
  have h3 : fib μ K 0 * (ENNReal.ofReal (dimE + 1) * beta (dimE) * μ (symHull K)) ≤
      μ K * μ K * beta (dimE) := by
    rw [← e1, ← e2]
    exact (lintegral_const_mul_le _ _).trans (lintegral_mono fun z => fib_layer μ hc hK h0 z)
  rw [fib_zero μ hc hK h0] at h3
  have h4 : (μ K * beta (dimE)) * μ (symHull K) ≤ (μ K * beta (dimE)) * (2 ^ dimE * μ K) := by
    have h5 : ENNReal.ofReal (1 / (2 ^ dimE * (dimE + 1))) * ENNReal.ofReal (dimE + 1) * 2 ^ dimE
        = 1 := by
      have : (2 : ℝ≥0∞) ^ dimE = ENNReal.ofReal (2 ^ dimE) := by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp
      rw [this, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_one]
      congr 1; field_simp
    calc (μ K * beta (dimE)) * μ (symHull K)
        = 2 ^ dimE * (μ K * ENNReal.ofReal (1 / (2 ^ dimE * (dimE + 1))) *
            (ENNReal.ofReal (dimE + 1) * beta (dimE) * μ (symHull K))) := by
          rw [← one_mul (μ K * beta (dimE) * μ (symHull K)), ← h5]; ring
      _ ≤ 2 ^ dimE * (μ K * μ K * beta (dimE)) := by gcongr
      _ = _ := by ring
  have hb0 : μ K * beta (dimE) ≠ 0 := mul_ne_zero hz (beta_ne_zero _)
  have hb1 : μ K * beta (dimE) ≠ ∞ := ENNReal.mul_ne_top hf (beta_ne_top _)
  exact (ENNReal.mul_le_mul_iff_right hb0 hb1).1 h4

end LpZonoid

module

public import Mathlib

@[expose] public section

/-!
# The Rogers--Shephard inequality for `conv (K ∪ -K)`

If `K` is compact and convex and contains the origin, then `|conv (K ∪ -K)| ≤ 2 ^ n * |K|`.
-/

open MeasureTheory Set Module
open scoped ENNReal Pointwise NNReal

namespace LpZonoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of all `(1 - θ) a - θ b` with `a, b ∈ K`. -/
def symHull (K : Set E) : Set E :=
  {x | ∃ θ ∈ Icc (0 : ℝ) 1, ∃ a ∈ K, ∃ b ∈ K, x = (1 - θ) • a - θ • b}

theorem symHull_eq_convexHull {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ K) :
    symHull K = convexHull ℝ (K ∪ -K) := by
  rw [hK.convexHull_union hK.neg ⟨0, h0⟩ ⟨0, by simpa using h0⟩]
  ext x
  rw [mem_convexJoin]
  constructor
  · rintro ⟨θ, hθ, a, ha, b, hb, rfl⟩
    exact ⟨a, ha, -b, by simpa using hb, 1 - θ, θ, by linarith [hθ.2], hθ.1, by ring,
      by simp [sub_eq_add_neg]⟩
  · rintro ⟨a, ha, b, hb, s, t, hs, ht, hst, rfl⟩
    refine ⟨t, ⟨ht, by linarith⟩, a, ha, -b, hb, ?_⟩
    rw [← hst]; simp

/-- The auxiliary body in `E × E × ℝ`. -/
def body (K : Set E) : Set (E × (E × ℝ)) :=
  (fun p : (E × E) × ℝ => ((1 - p.2) • p.1.1 - p.2 • p.1.2, ((1 - p.2) • p.1.1, p.2))) ''
    ((K ×ˢ K) ×ˢ Icc (0 : ℝ) 1)

theorem mem_body {K : Set E} {x y : E} {θ : ℝ} :
    (x, (y, θ)) ∈ body K ↔ θ ∈ Icc (0 : ℝ) 1 ∧ y ∈ (1 - θ) • K ∧ y - x ∈ θ • K := by
  constructor
  · rintro ⟨⟨⟨a, b⟩, s⟩, ⟨⟨ha, hb⟩, hs⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, rfl⟩ := h
    refine ⟨hs, ⟨a, ha, h2⟩, ⟨b, hb, ?_⟩⟩
    rw [← h1, ← h2]; simp
  · rintro ⟨hs, ⟨a, ha, h2⟩, ⟨b, hb, h3⟩⟩
    refine ⟨((a, b), θ), ⟨⟨ha, hb⟩, hs⟩, ?_⟩
    simp only at h2 h3
    simp [h2, h3]

theorem isCompact_body {K : Set E} (hK : IsCompact K) : IsCompact (body K) :=
  ((hK.prod hK).prod isCompact_Icc).image (by fun_prop)

theorem isCompact_symHull {K : Set E} (hK : IsCompact K) : IsCompact (symHull K) := by
  have : symHull K = Prod.fst '' body K := by
    ext x
    constructor
    · rintro ⟨θ, hθ, a, ha, b, hb, rfl⟩
      exact ⟨_, ⟨((a, b), θ), ⟨⟨ha, hb⟩, hθ⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨⟨a, b⟩, θ⟩, ⟨⟨ha, hb⟩, hθ⟩, rfl⟩, rfl⟩
      exact ⟨θ, hθ, a, ha, b, hb, rfl⟩
  rw [this]
  exact (isCompact_body hK).image continuous_fst

/-- Shrinking of fibres. -/
theorem fibre_shrink {K : Set E} (hK : Convex ℝ K) {x y₀ y₁ : E} {θ₀ θ₁ t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h0 : ((0 : E), (y₀, θ₀)) ∈ body K) (h1 : (x, (y₁, θ₁)) ∈ body K) :
    (t • x, ((1 - t) • y₀ + t • y₁, (1 - t) * θ₀ + t * θ₁)) ∈ body K := by
  rw [mem_body] at *
  obtain ⟨⟨a0, a1⟩, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := h0
  obtain ⟨⟨b0, b1⟩, ⟨w, hw, hw'⟩, ⟨z, hz, hz'⟩⟩ := h1
  simp only at hu' hv' hw' hz'
  have key : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → ∀ p ∈ K, ∀ q ∈ K, c • p + d • q ∈ (c + d) • K := by
    intro c d hc hd p hp q hq
    rw [hK.add_smul hc hd]
    exact Set.add_mem_add ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  have s0 : 0 ≤ 1 - t := by linarith
  refine ⟨⟨by positivity, by nlinarith⟩, ?_, ?_⟩
  · have := key ((1 - t) * (1 - θ₀)) (t * (1 - θ₁)) (mul_nonneg s0 (by linarith))
      (mul_nonneg ht0 (by linarith)) u hu w hw
    rw [mul_smul, mul_smul, hu', hw'] at this
    convert this using 2; ring
  · have := key ((1 - t) * θ₀) (t * θ₁) (mul_nonneg s0 a0) (mul_nonneg ht0 b0) v hv z hz
    rw [mul_smul, mul_smul, hv', hz'] at this
    convert this using 1
    simp only [smul_sub, sub_zero]; abel

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

local notation "dimE" => finrank ℝ E

/-- `∫ θ^n (1-θ)^n` over `[0,1]`. -/
noncomputable def beta (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ θ in Icc (0 : ℝ) 1, ENNReal.ofReal (θ ^ n) * ENNReal.ofReal ((1 - θ) ^ n)

theorem beta_ne_top (n : ℕ) : beta n ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ θ in Icc (0 : ℝ) 1, 1) (by simp) ?_
  refine setLIntegral_mono measurable_const fun θ hθ => ?_
  refine mul_le_one ?_ ?_ <;> rw [ENNReal.ofReal_le_one]
  · exact pow_le_one₀ hθ.1 hθ.2
  · exact pow_le_one₀ (by linarith [hθ.2]) (by linarith [hθ.1])

theorem beta_ne_zero (n : ℕ) : beta n ≠ 0 := by
  have h : 0 < ∫⁻ θ in Icc (0 : ℝ) 1, ENNReal.ofReal (θ ^ n) * ENNReal.ofReal ((1 - θ) ^ n) := by
    rw [setLIntegral_pos_iff (by fun_prop)]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (0 : ℝ) 1) ?_)
    · simp
    · intro θ hθ
      refine ⟨?_, Ioo_subset_Icc_self hθ⟩
      have h1 : 0 < θ ^ n := pow_pos hθ.1 n
      have h2 : 0 < (1 - θ) ^ n := pow_pos (by linarith [hθ.2]) n
      simp [Function.mem_support, h1, h2]
  exact h.ne'

theorem volume_body {K : Set E} (hK : IsCompact K) :
    (μ.prod (μ.prod volume)) (body K) = μ K * μ K * beta (dimE) := by
  have hm := (isCompact_body hK).measurableSet
  have hs : ∀ r : ℝ, MeasurableSet (r • K) := fun r => (hK.smul r).measurableSet
  rw [Measure.prod_apply_symm hm, lintegral_prod_symm' _ (measurable_measure_prodMk_right hm), beta,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun θ => ?_
  by_cases hθ : θ ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hθ]
    have : ∀ y : E, μ ((fun x => (x, (y, θ))) ⁻¹' body K) =
        ((1 - θ) • K).indicator (fun _ => ENNReal.ofReal (θ ^ dimE) * μ K) y := by
      intro y
      by_cases hy : y ∈ (1 - θ) • K
      · rw [indicator_of_mem hy, ← Measure.addHaar_smul_of_nonneg μ hθ.1,
          ← (Measure.measurePreserving_sub_left μ y).measure_preimage (hs θ).nullMeasurableSet]
        congr 1; ext x; simp [mem_body, hy, hθ.1, hθ.2]
      · rw [indicator_of_notMem hy]
        have : (fun x => (x, (y, θ))) ⁻¹' body K = ∅ := by
          ext x; simp [mem_body, hy]
        simp [this]
    simp_rw [this]
    rw [lintegral_indicator (hs _), setLIntegral_const,
      Measure.addHaar_smul_of_nonneg μ (by linarith [hθ.2] : (0 : ℝ) ≤ 1 - θ)]
    ring
  · rw [indicator_of_notMem hθ]
    have : ∀ y : E, (fun x => (x, (y, θ))) ⁻¹' body K = ∅ := by
      intro y; ext x; simp only [mem_preimage, mem_body, mem_empty_iff_false, iff_false]
      exact fun h => hθ h.1
    simp [this]

end LpZonoid

module

public import LpZonoid.Defs

@[expose] public section

/-!
# The radial density and its tails
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal

namespace LpZonoid

/-- The Weibull density `p s^(p-1) exp (-s^p)` on the positive half-line. -/
noncomputable def dens (p s : ℝ) : ℝ≥0∞ :=
  if 0 < s then ENNReal.ofReal (p * s ^ (p - 1) * Real.exp (-s ^ p)) else 0

theorem measurable_dens (p : ℝ) : Measurable (dens p) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem lintegral_dens_tail {p : ℝ} (hp : 0 < p) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ s, dens p s * (if a ≤ s then 1 else 0) = ENNReal.ofReal (Real.exp (-a ^ p)) := by
  let F : ℝ → ℝ := fun s => -Real.exp (-s ^ p)
  let F' : ℝ → ℝ := fun s => p * s ^ (p - 1) * Real.exp (-s ^ p)
  have hd : ∀ s ∈ Ioi a, HasDerivAt F (F' s) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_le_of_lt ha hs
    have h := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hs0.ne')).neg.exp).neg
    convert h using 1
    simp only [F', Pi.neg_apply]; ring
  have hF'0 : ∀ s ∈ Ioi a, 0 ≤ F' s := by
    intro s hs
    have hs0 : 0 < s := lt_of_le_of_lt ha hs
    simp only [F']; positivity
  have hcF : Continuous F := by
    refine (Real.continuous_exp.comp (Continuous.neg ?_)).neg
    exact Real.continuous_rpow_const hp.le
  have hlim : Tendsto F atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop hp)).neg
    simpa using this
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcF.continuousWithinAt hd hF'0 hlim
  have hion := integrableOn_Ioi_deriv_of_nonneg hcF.continuousWithinAt hd hF'0 hlim
  have hae : (fun s => dens p s * (if a ≤ s then 1 else 0)) =ᵐ[volume]
      (Ioi a).indicator fun s => ENNReal.ofReal (F' s) := by
    have : ∀ᵐ s : ℝ, s ≠ a := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with s hs
    by_cases h : a < s
    · rw [indicator_of_mem (show s ∈ Ioi a from h), if_pos h.le, mul_one, dens,
        if_pos (lt_of_le_of_lt ha h)]
    · rw [indicator_of_notMem (show s ∉ Ioi a from h),
        if_neg (fun h' => h (lt_of_le_of_ne h' hs.symm)), mul_zero]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal hion
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hF'0)), hint]
  simp [F]

variable {κ ι J : Type*} [Fintype κ] [Fintype ι]

/-- Vectors which share a radius are opposite. -/
def Opp (ρ : ι → J) (b : ι → κ → ℝ) : Prop :=
  ∀ i i', i ≠ i' → ρ i = ρ i' → b i' = -b i

open Classical in
/-- The contribution of the vectors with radius `j` to `hp`. -/
noncomputable def hpj (p : ℝ) (ρ : ι → J) (b : ι → κ → ℝ) (j : J) (u : κ → ℝ) : ℝ :=
  ∑ i, if ρ i = j then max (u ⬝ᵥ b i) 0 ^ p else 0

theorem sum_hpj [Fintype J] (p : ℝ) (ρ : ι → J) (b : ι → κ → ℝ) (u : κ → ℝ) :
    ∑ j, hpj p ρ b j u = hp p b u := by
  classical
  unfold hpj hp
  rw [Finset.sum_comm]
  simp

omit [Fintype ι] in
theorem Opp.neg {ρ : ι → J} {b : ι → κ → ℝ} (H : Opp ρ b) {i i' : ι} (h : i ≠ i')
    (hr : ρ i = ρ i') (u : κ → ℝ) : u ⬝ᵥ b i' = -(u ⬝ᵥ b i) := by
  rw [H i i' h hr, dotProduct_neg]

theorem hpj_eq {p : ℝ} (hp0 : 0 < p) {ρ : ι → J} {b : ι → κ → ℝ} (H : Opp ρ b) {u : κ → ℝ} {i : ι}
    (hi : 0 < u ⬝ᵥ b i) : hpj p ρ b (ρ i) u = (u ⬝ᵥ b i) ^ p := by
  unfold hpj
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, max_eq_left hi.le]
  · intro i' _ hne
    split_ifs with h
    · rw [H.neg hne.symm h.symm, max_eq_right (by linarith), Real.zero_rpow hp0.ne']
    · rfl
  · intro h; exact absurd (Finset.mem_univ i) h

open Classical in
theorem lintegral_dens_fibre {p : ℝ} (hp0 : 0 < p) {ρ : ι → J} {b : ι → κ → ℝ} (H : Opp ρ b)
    (j : J) (u : κ → ℝ) :
    ∫⁻ s, dens p s * (if ∀ i, ρ i = j → u ⬝ᵥ b i ≤ s then 1 else 0) =
      ENNReal.ofReal (Real.exp (-hpj p ρ b j u)) := by
  by_cases h : ∃ i, ρ i = j ∧ 0 < u ⬝ᵥ b i
  · obtain ⟨i, rfl, hi⟩ := h
    rw [hpj_eq hp0 H hi, ← lintegral_dens_tail hp0 hi.le]
    refine lintegral_congr fun s => ?_
    by_cases hs : 0 < s
    · congr 2
      refine propext ⟨fun h => h i rfl, fun h i' hi' => ?_⟩
      by_cases hne : i = i'
      · exact hne ▸ h
      · rw [H.neg hne hi'.symm]; linarith
    · simp [dens, hs]
  · push Not at h
    have h0 : hpj p ρ b j u = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hi
      · rw [max_eq_right (h i hi), Real.zero_rpow hp0.ne']
      · rfl
    have h1 := lintegral_dens_tail hp0 (le_refl (0 : ℝ))
    rw [Real.zero_rpow hp0.ne'] at h1
    rw [h0, ← h1]
    refine lintegral_congr fun s => ?_
    by_cases hs : 0 < s
    · rw [if_pos hs.le, if_pos fun i hi => (h i hi).trans hs.le]
    · simp [dens, hs]

end LpZonoid

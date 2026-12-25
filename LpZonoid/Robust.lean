module

public import LpZonoid.Endpoints

@[expose] public section

/-!
# Stability of strict inequality
-/

open MeasureTheory Set Matrix Filter Topology Metric
open scoped ENNReal Pointwise

namespace LpZonoid

variable {κ : Type*} [Fintype κ]

theorem hausdorff_le_of_close {ε : ℝ} {K L : Set (κ → ℝ)} (h : Close ε K L) :
    hausdorffEDist K L ≤ ENNReal.ofReal ε := by
  refine hausdorffEDist_le_of_mem_edist (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨y, hy, h1⟩ := h.1 x hx
    exact ⟨y, hy, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal h1⟩
  · obtain ⟨y, hy, h1⟩ := h.2 x hx
    exact ⟨y, hy, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal h1⟩

theorem close_symHull {ε : ℝ} {K L : Set (κ → ℝ)} (h : Close ε K L) :
    Close ε (symHull K) (symHull L) := by
  have key : ∀ {K L : Set (κ → ℝ)}, (∀ x ∈ K, ∃ y ∈ L, dist x y ≤ ε) →
      ∀ x ∈ symHull K, ∃ y ∈ symHull L, dist x y ≤ ε := by
    rintro K L h _ ⟨θ, hθ, a, ha, b, hb, rfl⟩
    obtain ⟨a', ha', h1⟩ := h a ha
    obtain ⟨b', hb', h2⟩ := h b hb
    refine ⟨_, ⟨θ, hθ, a', ha', b', hb', rfl⟩, ?_⟩
    have h0 : 0 ≤ 1 - θ := by linarith [hθ.2]
    calc _ ≤ dist ((1 - θ) • a) ((1 - θ) • a') + dist (θ • b) (θ • b') := dist_sub_sub_le _ _ _ _
      _ = (1 - θ) * dist a a' + θ * dist b b' := by
          rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg h0, Real.norm_of_nonneg hθ.1]
      _ ≤ (1 - θ) * ε + θ * ε := by
          have := hθ.1
          gcongr
      _ = ε := by ring
  exact ⟨key h.1, key h.2⟩

theorem mem_of_close {K K' : Set (κ → ℝ)} (hK : IsCompact K) (hKn : K.Nonempty)
    (hK' : IsCompact K') (hc' : Convex ℝ K') (hKn' : K'.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (hc : Close ε K' K) {x : κ → ℝ} (hx : closedBall x ε ⊆ K) : x ∈ K' := by
  rw [eq_of_supp hK' hc' hKn']
  intro u
  obtain ⟨s, hs, hus⟩ := exists_dir u
  have h2 := le_supp hK (hx (show x + ε • s ∈ closedBall x ε by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hε]
    exact mul_le_of_le_one_right hε hs)) u
  rw [dotProduct_add, dotProduct_smul, hus, smul_eq_mul] at h2
  have h3 := supp_le_add hKn hK' hc.2 u
  linarith

/-- If the inequality is strict for a convex body, then it is uniformly strict nearby. -/
theorem exists_gap {P₀ : Set (κ → ℝ)} (h₀ : IsCompact P₀) (hc₀ : Convex ℝ P₀)
    (hz₀ : (0 : κ → ℝ) ∈ P₀)
    (hlt : volume (symHull P₀) < 2 ^ Fintype.card κ * volume P₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ d : ℝ≥0∞, d ≠ 0 ∧ ∀ P : Set (κ → ℝ), IsCompact P → Convex ℝ P →
      (0 : κ → ℝ) ∈ P → Close ε P P₀ →
      volume (symHull P) + d ≤ 2 ^ Fintype.card κ * volume P := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n : ℕ, ∃ P : Set (κ → ℝ), IsCompact P ∧ Convex ℝ P ∧ (0 : κ → ℝ) ∈ P ∧
      Close (1 / ((n : ℝ) + 1)) P P₀ ∧
      2 ^ Fintype.card κ * volume P < volume (symHull P) + ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
    hcon _ (by positivity) _ (by simp)
  choose P hP hPc hP0 hcl hPlt using h1
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hS : IsCompact (symHull P₀) := by
    have h : symHull P₀ = (fun z : ℝ × (κ → ℝ) × (κ → ℝ) => (1 - z.1) • z.2.1 - z.1 • z.2.2) ''
        (Icc 0 1 ×ˢ P₀ ×ˢ P₀) := by
      ext x
      constructor
      · rintro ⟨θ, hθ, a, ha, b, hb, rfl⟩; exact ⟨(θ, a, b), ⟨hθ, ha, hb⟩, rfl⟩
      · rintro ⟨⟨θ, a, b⟩, ⟨hθ, ha, hb⟩, rfl⟩; exact ⟨θ, hθ, a, ha, b, hb, rfl⟩
    rw [h]
    exact (isCompact_Icc.prod (h₀.prod h₀)).image (by fun_prop)
  have h2 : limsup (fun n => volume (symHull (P n))) atTop ≤ volume (symHull P₀) := by
    refine limsup_volume_le hS ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) ?_ (fun _ => zero_le)
      fun n => hausdorff_le_of_close (close_symHull (hcl n))
    have := (ENNReal.continuous_ofReal.tendsto 0).comp hε
    rwa [ENNReal.ofReal_zero] at this
  have h3 : volume P₀ ≤ liminf (fun n => volume (P n)) atTop := by
    refine volume_le_liminf hc₀ (fun n => (hP n).isClosed) fun x hx => ?_
    obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    filter_upwards [hε.eventually (gt_mem_nhds hδ)] with n hn
    exact mem_of_close h₀ ⟨0, hz₀⟩ (hP n) (hPc n) ⟨0, hP0 n⟩ (by positivity) (hcl n)
      ((closedBall_subset_closedBall hn.le).trans hb)
  have h4 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  refine absurd hlt (not_lt.2 ?_)
  calc 2 ^ Fintype.card κ * volume P₀
      ≤ 2 ^ Fintype.card κ * liminf (fun n => volume (P n)) atTop := by gcongr
    _ = liminf (fun n => 2 ^ Fintype.card κ * volume (P n)) atTop :=
        (ENNReal.liminf_const_mul_of_ne_top (by finiteness)).symm
    _ ≤ limsup (fun n => 2 ^ Fintype.card κ * volume (P n)) atTop := liminf_le_limsup
    _ ≤ limsup ((fun n => volume (symHull (P n))) + fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop :=
        limsup_le_limsup (.of_forall fun n => (hPlt n).le)
    _ ≤ limsup (fun n => volume (symHull (P n))) atTop +
          limsup (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop := ENNReal.limsup_add_le _ _
    _ ≤ volume (symHull P₀) + 0 := by gcongr; exact h4.limsup_eq.le
    _ = _ := add_zero _

end LpZonoid

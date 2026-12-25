module

public import LpZonoid.Support

@[expose] public section

/-!
# Volumes of convex bodies under Hausdorff limits
-/

open MeasureTheory Set Matrix Filter Topology Metric
open scoped ENNReal Pointwise

namespace LpZonoid

variable {κ : Type*} [Fintype κ]

/-- The `ℓ_1` norm, dual to the norm of `κ → ℝ`. -/
def oneNorm (u : κ → ℝ) : ℝ := ∑ k, |u k|

theorem oneNorm_nonneg (u : κ → ℝ) : 0 ≤ oneNorm u := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem dot_le_norm (u x : κ → ℝ) : u ⬝ᵥ x ≤ oneNorm u * ‖x‖ := by
  rw [oneNorm, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x k) (abs_nonneg _)

theorem exists_dir (u : κ → ℝ) : ∃ s : κ → ℝ, ‖s‖ ≤ 1 ∧ u ⬝ᵥ s = oneNorm u := by
  refine ⟨fun k => SignType.sign (u k), (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_, ?_⟩
  · rcases lt_trichotomy (u k) 0 with h | h | h <;> simp [h]
  · exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]; exact sign_mul_self _

theorem bddAbove_supp {K : Set (κ → ℝ)} (hK : IsCompact K) (u : κ → ℝ) :
    BddAbove ((fun x => u ⬝ᵥ x) '' K) :=
  (hK.image (Continuous.dotProduct continuous_const continuous_id)).bddAbove

theorem le_supp {K : Set (κ → ℝ)} (hK : IsCompact K) {x : κ → ℝ} (hx : x ∈ K) (u : κ → ℝ) :
    u ⬝ᵥ x ≤ supp K u := le_csSup (bddAbove_supp hK u) ⟨x, hx, rfl⟩

/-- Support functions are close if the sets are close. -/
theorem supp_le_add {K L : Set (κ → ℝ)} (hKn : K.Nonempty) (hL : IsCompact L) {ε : ℝ}
    (h : ∀ x ∈ K, ∃ y ∈ L, dist x y ≤ ε) (u : κ → ℝ) :
    supp K u ≤ supp L u + ε * oneNorm u := by
  refine csSup_le (hKn.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := h x hx
  have h1 : u ⬝ᵥ x = u ⬝ᵥ y + u ⬝ᵥ (x - y) := by rw [dotProduct_sub]; ring
  have h2 := dot_le_norm u (x - y)
  rw [← dist_eq_norm] at h2
  have h3 := mul_le_mul_of_nonneg_left hxy (oneNorm_nonneg u)
  simp only
  rw [h1]
  linarith [le_supp hL hy u]

theorem supp_nonneg {K : Set (κ → ℝ)} (hK : IsCompact K) (h0 : (0 : κ → ℝ) ∈ K) (u : κ → ℝ) :
    0 ≤ supp K u := by
  have := le_supp hK h0 u
  rwa [dotProduct_zero] at this

theorem rpow_sum_le {p a b a' b' e : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a')
    (hb' : 0 ≤ b') (he : 0 ≤ e) (h1 : a ≤ a' + e) (h2 : b ≤ b' + e) :
    (a ^ p + b ^ p) ^ p⁻¹ ≤ (a' ^ p + b' ^ p) ^ p⁻¹ + 2 * e := by
  have hp0 : 0 < p := by linarith
  have h3 := Real.Lp_add_le_of_nonneg (Finset.univ : Finset (Fin 2)) hp
    (f := ![a', b']) (g := ![e, e])
    (by intro i _; fin_cases i <;> simpa) (by intro i _; fin_cases i <;> simpa)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_div] at h3
  have h4 : (a ^ p + b ^ p) ^ p⁻¹ ≤ ((a' + e) ^ p + (b' + e) ^ p) ^ p⁻¹ := by gcongr
  have h5 : (e ^ p + e ^ p) ^ p⁻¹ ≤ 2 * e := by
    rw [← two_mul, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul he,
      mul_inv_cancel₀ hp0.ne', Real.rpow_one]
    refine mul_le_mul_of_nonneg_right ?_ he
    calc (2 : ℝ) ^ p⁻¹ ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (inv_le_one_of_one_le₀ hp)
      _ = 2 := Real.rpow_one 2
  linarith

theorem isClosed_firey (p : ℝ) (K L : Set (κ → ℝ)) : IsClosed (firey p K L) := by
  simp only [firey, setOf_forall]
  exact isClosed_iInter fun u =>
    isClosed_le (Continuous.dotProduct continuous_const continuous_id) continuous_const

theorem convex_firey (p : ℝ) (K L : Set (κ → ℝ)) : Convex ℝ (firey p K L) := by
  intro x hx y hy r s hr hs hrs u
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc _ ≤ r * (supp K u ^ p + supp L u ^ p) ^ p⁻¹ + s * (supp K u ^ p + supp L u ^ p) ^ p⁻¹ := by
        gcongr
        · exact hx u
        · exact hy u
    _ = _ := by rw [← add_mul, hrs, one_mul]

/-- The two one-sided estimates which together bound the Hausdorff distance. -/
def Close (ε : ℝ) (K L : Set (κ → ℝ)) : Prop :=
  (∀ x ∈ K, ∃ y ∈ L, dist x y ≤ ε) ∧ ∀ x ∈ L, ∃ y ∈ K, dist x y ≤ ε

theorem close_of_hausdorff {ε : ℝ} (hε : 0 < ε) {K L : Set (κ → ℝ)}
    (h : hausdorffEDist K L < ENNReal.ofReal ε) : Close ε K L := by
  constructor
  · intro x hx
    obtain ⟨y, hy, h1⟩ := exists_edist_lt_of_hausdorffEDist_lt hx h
    refine ⟨y, hy, ?_⟩
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at h1
    exact h1.le
  · intro x hx
    rw [hausdorffEDist_comm] at h
    obtain ⟨y, hy, h1⟩ := exists_edist_lt_of_hausdorffEDist_lt hx h
    refine ⟨y, hy, ?_⟩
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at h1
    exact h1.le

/-- Interior points of a Firey sum lie in the Firey sums of nearby sets. -/
theorem mem_firey_of_close {p : ℝ} (hp : 1 ≤ p) {K L K' L' : Set (κ → ℝ)} (hK : IsCompact K)
    (hK' : IsCompact K') (hL : IsCompact L) (hL' : IsCompact L')
    (h0 : (0 : κ → ℝ) ∈ K) (h0' : (0 : κ → ℝ) ∈ K') (h1 : (0 : κ → ℝ) ∈ L) (h1' : (0 : κ → ℝ) ∈ L')
    {ε : ℝ} (hε : 0 ≤ ε) (hc : Close ε K' K) (hd : Close ε L' L) {x : κ → ℝ}
    (hx : closedBall x (2 * ε) ⊆ firey p K L) : x ∈ firey p K' L' := by
  intro u
  obtain ⟨s, hs, hus⟩ := exists_dir u
  have h2 := hx (show x + (2 * ε) • s ∈ closedBall x (2 * ε) by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hs) u
  rw [dotProduct_add, dotProduct_smul, hus, smul_eq_mul] at h2
  have h3 := rpow_sum_le hp (supp_nonneg hK h0 u) (supp_nonneg hL h1 u) (supp_nonneg hK' h0' u)
    (supp_nonneg hL' h1' u) (mul_nonneg hε (oneNorm_nonneg u))
    (supp_le_add ⟨0, h0⟩ hK' hc.2 u) (supp_le_add ⟨0, h1⟩ hL' hd.2 u)
  linarith

theorem close_neg {ε : ℝ} {K L : Set (κ → ℝ)} (h : Close ε K L) : Close ε (-K) (-L) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, h1⟩ := h.1 (-x) hx
    exact ⟨-y, by simpa using hy, by rw [← dist_neg_neg, neg_neg]; exact h1⟩
  · obtain ⟨y, hy, h1⟩ := h.2 (-x) hx
    exact ⟨-y, by simpa using hy, by rw [← dist_neg_neg, neg_neg]; exact h1⟩

/-- Fatou's lemma for sets which eventually contain the interior points of a convex set. -/
theorem volume_le_liminf {W : Set (κ → ℝ)} (hW : Convex ℝ W) {Wk : ℕ → Set (κ → ℝ)}
    (hm : ∀ k, IsClosed (Wk k)) (h : ∀ x ∈ interior W, ∀ᶠ k in atTop, x ∈ Wk k) :
    volume W ≤ liminf (fun k => volume (Wk k)) atTop := by
  have h1 : volume W = volume (interior W) :=
    le_antisymm ((measure_mono (subset_closure.trans
      (closure_eq_interior_union_frontier W).subset)).trans ((measure_union_le _ _).trans_eq
        (by rw [Convex.addHaar_frontier volume hW, add_zero]))) (measure_mono interior_subset)
  rw [h1, ← lintegral_indicator_one isOpen_interior.measurableSet]
  have h2 : ∀ x, (interior W).indicator (1 : (κ → ℝ) → ℝ≥0∞) x ≤
      liminf (fun k => (Wk k).indicator (1 : (κ → ℝ) → ℝ≥0∞) x) atTop := by
    intro x
    by_cases hx : x ∈ interior W
    · refine le_liminf_of_le (by isBoundedDefault) ((h x hx).mono fun k hk => ?_)
      rw [indicator_of_mem hx, indicator_of_mem hk]
    · rw [indicator_of_notMem hx]; exact zero_le
  refine (lintegral_mono h2).trans ((lintegral_liminf_le fun k =>
    measurable_one.indicator (hm k).measurableSet).trans_eq ?_)
  simp only [lintegral_indicator_one (hm _).measurableSet]

theorem volume_firey_le_liminf {p : ℝ} (hp : 1 ≤ p) {Z : Set (κ → ℝ)} (hZ : IsCompact Z)
    (h0 : (0 : κ → ℝ) ∈ Z) {K : ℕ → Set (κ → ℝ)} (hK : ∀ k, IsCompact (K k))
    (hK0 : ∀ k, (0 : κ → ℝ) ∈ K k)
    (hlim : Tendsto (fun k => hausdorffEDist (K k) Z) atTop (𝓝 0)) :
    volume (firey p Z (-Z)) ≤ liminf (fun k => volume (firey p (K k) (-K k))) atTop := by
  refine volume_le_liminf (convex_firey _ _ _) (fun k => isClosed_firey _ _ _) fun x hx => ?_
  obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hδ2 : 0 < δ / 2 := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ2))] with k hk
  have hc := close_of_hausdorff hδ2 hk
  exact mem_firey_of_close hp hZ (hK k) hZ.neg (hK k).neg h0 (hK0 k) (by simpa using h0)
    (by simpa using hK0 k) hδ2.le hc (close_neg hc) (by rwa [mul_div_cancel₀ _ two_ne_zero])

theorem limsup_volume_le {Z : Set (κ → ℝ)} (hZ : IsCompact Z) {K : ℕ → Set (κ → ℝ)}
    (hlim : Tendsto (fun k => hausdorffEDist (K k) Z) atTop (𝓝 0)) :
    limsup (fun k => volume (K k)) atTop ≤ volume Z := by
  have h1 : Tendsto (fun r => volume (cthickening r Z)) (𝓝[>] 0) (𝓝 (volume Z)) :=
    (tendsto_measure_cthickening_of_isCompact hZ).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun δ hδ => ?_)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))] with k hk
  refine measure_mono fun x hx => ?_
  obtain ⟨y, hy, h2⟩ := (close_of_hausdorff hδ hk).1 x hx
  exact mem_cthickening_of_dist_le x y δ Z hy h2

end LpZonoid

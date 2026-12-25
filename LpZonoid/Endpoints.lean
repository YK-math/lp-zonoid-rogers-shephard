module

public import LpZonoid.Zonoid

@[expose] public section

/-!
# The cases `p = 1` and `p = ∞`
-/

open MeasureTheory Set Matrix Filter Topology Metric
open scoped ENNReal Pointwise

namespace LpZonoid

variable {κ m : Type*} [Fintype κ] [Fintype m]

/-- The case `p = ∞`: the Firey sum is the convex hull of the union. Every convex body containing
the origin is an asymmetric `L_∞`-zonoid. -/
theorem volume_convexHull_neg_le {K : Set (κ → ℝ)} (hc : IsCompact K) (hK : Convex ℝ K)
    (h0 : (0 : κ → ℝ) ∈ K) :
    volume (convexHull ℝ (K ∪ -K)) ≤ 2 ^ Fintype.card κ * volume K := by
  rw [← symHull_eq_convexHull hK h0]
  simpa using measure_symHull_le (volume : Measure (κ → ℝ)) hc hK h0

theorem eq_of_supp {K : Set (κ → ℝ)} (hc : IsCompact K) (hK : Convex ℝ K) (hn : K.Nonempty) :
    K = {x | ∀ u, u ⬝ᵥ x ≤ supp K u} := by
  refine Subset.antisymm (fun x hx u => le_supp hc hx u) fun x hx => ?_
  by_contra h
  obtain ⟨f, s, h1, h2⟩ := geometric_hahn_banach_closed_point hK hc.isClosed h
  obtain ⟨v, hv⟩ := exists_dot f
  have h3 : supp K v ≤ s := csSup_le (hn.image _) (by
    rintro _ ⟨y, hy, rfl⟩
    have := h1 y hy
    rw [hv] at this; exact this.le)
  rw [hv] at h2
  exact absurd (hx v) (not_le.2 (h3.trans_lt h2))

theorem eventually_close {Z : Set (κ → ℝ)} {K : ℕ → Set (κ → ℝ)}
    (hlim : Tendsto (fun k => hausdorffEDist (K k) Z) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, Close ε (K k) Z :=
  (hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).mono fun _ h => close_of_hausdorff hε h

theorem tendsto_supp {Z : Set (κ → ℝ)} (hZ : IsCompact Z) (hZn : Z.Nonempty)
    {K : ℕ → Set (κ → ℝ)} (hK : ∀ k, IsCompact (K k)) (hKn : ∀ k, (K k).Nonempty)
    (hlim : Tendsto (fun k => hausdorffEDist (K k) Z) atTop (𝓝 0)) (u : κ → ℝ) :
    Tendsto (fun k => supp (K k) u) atTop (𝓝 (supp Z u)) := by
  rw [Metric.tendsto_atTop']
  intro δ hδ
  have hN := oneNorm_nonneg u
  have hε : 0 < δ / (2 * (oneNorm u + 1)) := by positivity
  obtain ⟨n, hn⟩ := eventually_atTop.1 (eventually_close hlim hε)
  refine ⟨n, fun k hk => ?_⟩
  have h := hn k hk.le
  have h1 := supp_le_add (hKn k) hZ h.1 u
  have h2 := supp_le_add hZn (hK k) h.2 u
  have h3 : δ / (2 * (oneNorm u + 1)) * oneNorm u < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem convex_of_limit {Z : Set (κ → ℝ)} (hZ : IsClosed Z) {K : ℕ → Set (κ → ℝ)}
    (hK : ∀ k, Convex ℝ (K k))
    (hlim : Tendsto (fun k => hausdorffEDist (K k) Z) atTop (𝓝 0)) : Convex ℝ Z := by
  intro x hx y hy r s hr hs hrs
  rw [← hZ.closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨k, hk⟩ := (eventually_close hlim (half_pos (half_pos hδ))).exists
  obtain ⟨x', hx', h1⟩ := hk.2 x hx
  obtain ⟨y', hy', h2⟩ := hk.2 y hy
  obtain ⟨z, hz, h3⟩ := hk.1 _ (hK k hx' hy' hr hs hrs)
  refine ⟨z, hz, ?_⟩
  have h4 : dist (r • x + s • y) (r • x' + s • y') ≤ δ / 2 / 2 := by
    calc _ ≤ dist (r • x) (r • x') + dist (s • y) (s • y') := dist_add_add_le _ _ _ _
      _ = r * dist x x' + s * dist y y' := by
          rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs]
      _ ≤ r * (δ / 2 / 2) + s * (δ / 2 / 2) := by gcongr
      _ = _ := by rw [← add_mul, hrs, one_mul]
  linarith [dist_triangle (r • x + s • y) (r • x' + s • y') z]

omit [Fintype κ] in
theorem max_neg_eq (s : ℝ) : max (-s) 0 = max s 0 - s := by
  rcases le_total s 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

theorem zonotope_one (a : m → κ → ℝ) :
    zonotope 1 a = {x | ∀ u, u ⬝ᵥ x ≤ ∑ i, max (u ⬝ᵥ a i) 0} := by
  simp [zonotope]

theorem supp_zonotope_one (a : m → κ → ℝ) (u : κ → ℝ) :
    supp (zonotope 1 a) u = ∑ i, max (u ⬝ᵥ a i) 0 := by
  classical
  rw [zonotope_one]
  refine IsGreatest.csSup_eq ⟨⟨∑ i, (if 0 ≤ u ⬝ᵥ a i then (1 : ℝ) else 0) • a i, fun v => ?_, ?_⟩, ?_⟩
  · rw [dotProduct_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · rw [one_smul]; exact le_max_left _ _
    · rw [zero_smul, dotProduct_zero]; exact le_max_right _ _
  · change u ⬝ᵥ _ = _
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [one_smul, max_eq_left h]
    · rw [zero_smul, dotProduct_zero, max_eq_right (not_le.1 h).le]
  · rintro _ ⟨x, hx, rfl⟩; exact hx u

theorem isCompact_zonotope_one (a : m → κ → ℝ) : IsCompact (zonotope 1 a) := by
  rw [zonotope_one]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [setOf_forall]
    exact isClosed_iInter fun u =>
      isClosed_le (Continuous.dotProduct continuous_const continuous_id) continuous_const
  · classical
    refine (Metric.isBounded_Icc (fun k => -∑ i, max (-Pi.single k 1 ⬝ᵥ a i) 0)
      (fun k => ∑ i, max (Pi.single k 1 ⬝ᵥ a i) 0)).subset fun x hx => ⟨fun k => ?_, fun k => ?_⟩
    · have := hx (-Pi.single k 1)
      rw [neg_dotProduct, single_one_dotProduct] at this
      linarith
    · have := hx (Pi.single k 1)
      rwa [single_one_dotProduct] at this

theorem convex_zonotope (p : ℝ) (a : m → κ → ℝ) : Convex ℝ (zonotope p a) := by
  simp only [zonotope, setOf_forall]
  refine convex_iInter fun u => ?_
  exact convex_halfSpace_le (f := fun x => u ⬝ᵥ x)
    ⟨fun x y => dotProduct_add _ _ _, fun c x => dotProduct_smul _ _ _⟩ _

theorem IsZonoid.convex {p : ℝ} {Z : Set (κ → ℝ)} (h : IsZonoid p Z) : Convex ℝ Z := by
  obtain ⟨hc, N, a, hlim⟩ := h
  exact convex_of_limit hc.isClosed (fun k => convex_zonotope p (a k)) hlim

/-- An asymmetric `L_1`-zonoid is centrally symmetric. -/
theorem supp_sub_supp_neg {Z : Set (κ → ℝ)} (hZ : IsZonoid 1 Z) :
    ∃ s : κ → ℝ, ∀ u, supp Z u - supp Z (-u) = u ⬝ᵥ s := by
  classical
  have h0 := hZ.zero_mem
  obtain ⟨hc, N, a, hlim⟩ := hZ
  have h1 := tendsto_supp hc ⟨0, h0⟩ (fun k => isCompact_zonotope_one (a k))
    (fun k => ⟨0, zero_mem_zonotope 1 (a k)⟩) hlim
  have h2 : ∀ u, Tendsto (fun k => u ⬝ᵥ ∑ i, a k i) atTop (𝓝 (supp Z u - supp Z (-u))) := by
    intro u
    refine ((h1 u).sub (h1 (-u))).congr fun k => ?_
    rw [supp_zonotope_one, supp_zonotope_one, dotProduct_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_dotProduct, max_neg_eq]; ring
  refine ⟨fun l => supp Z (Pi.single l 1) - supp Z (-Pi.single l 1), fun u => ?_⟩
  refine tendsto_nhds_unique (h2 u) ?_
  refine tendsto_finsetSum _ fun l _ => ?_
  refine Tendsto.const_mul _ ((h2 (Pi.single l 1)).congr fun k => ?_)
  rw [single_one_dotProduct]

/-- The case `p = 1`: equality always holds. -/
theorem volume_firey_one {Z : Set (κ → ℝ)} (hZ : IsZonoid 1 Z) :
    volume (firey 1 Z (-Z)) = 2 ^ Fintype.card κ * volume Z := by
  obtain ⟨s, hs⟩ := supp_sub_supp_neg hZ
  have e : firey 1 Z (-Z) = (fun x => x + s) ⁻¹' ((2 : ℝ) • Z) := by
    ext x
    rw [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ (two_ne_zero)]
    conv_rhs => rw [eq_of_supp hZ.1 hZ.convex ⟨0, hZ.zero_mem⟩]
    simp only [firey, Real.rpow_one, inv_one, supp_neg, mem_ofPred_eq, dotProduct_smul,
      dotProduct_add, smul_eq_mul]
    refine forall_congr' fun u => ?_
    have := hs u
    constructor <;> intro h <;> linarith
  rw [e, measure_preimage_add_right, Measure.addHaar_smul]
  simp

end LpZonoid

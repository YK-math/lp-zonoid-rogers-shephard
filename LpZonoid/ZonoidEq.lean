module

public import LpZonoid.Cluster
public import LpZonoid.Robust

@[expose] public section

/-!
# Equality cases for asymmetric `L_p`-zonoids
-/

open MeasureTheory Set Matrix Filter Topology Metric
open scoped ENNReal Pointwise

namespace LpZonoid

variable {κ : Type*} [Fintype κ]

theorem Close.mono {ε δ : ℝ} (h : ε ≤ δ) {K L : Set (κ → ℝ)} (hc : Close ε K L) : Close δ K L :=
  ⟨fun x hx => (hc.1 x hx).imp fun _ hy => ⟨hy.1, hy.2.trans h⟩,
    fun x hx => (hc.2 x hx).imp fun _ hy => ⟨hy.1, hy.2.trans h⟩⟩

variable {p q : ℝ} {𝓤 : Ultrafilter ℕ} {N : ℕ → ℕ} {a : (k : ℕ) → Fin (N k) → κ → ℝ} {M : ℝ}

/-- If the limit directions are not simplicial, there is a uniform volume deficit. -/
theorem exists_deficit [DecidableEq κ] (hpq : p.HolderConjugate q)
    (hM : ∀ᶠ k in (𝓤 : Filter ℕ), ∑ i, ‖a k i‖ ^ p ≤ M)
    (h1 : ∃ f, (rowM (Subtype.val : limDir p 𝓤 a → κ → ℝ) f).det ≠ 0)
    (h2 : ¬ Simplicial (Subtype.val : limDir p 𝓤 a → κ → ℝ)) :
    ∃ d : ℝ≥0∞, d ≠ 0 ∧ ∀ᶠ k in (𝓤 : Filter ℕ),
      volume (lqBody q 1 (dbl (a k))) + d ≤ 2 ^ Fintype.card κ * volume (lqBody q 1 (a k)) := by
  classical
  obtain ⟨f, hf, j, β, hβ, k₀, hk₀⟩ := exists_neg_coord h1 h2
  let b : Option κ → κ → ℝ := fun o => (o.elim j f : limDir p 𝓤 a)
  have hbS : ∀ o, b o ∈ limDir p 𝓤 a := fun o => (o.elim j f).2
  have hfb : (rowM b some).det ≠ 0 := hf
  have hjf : ∀ k, j ≠ f k := by
    intro k hk
    have h3 : ∑ l, β l • (f l : κ → ℝ) = ∑ l, (Pi.single k 1 : κ → ℝ) l • (f l : κ → ℝ) := by
      rw [← hβ, hk]; simp [Pi.single_apply]
    have h4 : β = Pi.single k 1 := funext (coord_unique hf h3)
    rw [h4, Pi.single_apply] at hk₀
    split_ifs at hk₀ <;> linarith
  have hfi : Function.Injective f := by
    intro k l h
    by_contra hkl
    exact hf (Matrix.det_zero_of_row_eq hkl (by ext l; simp [rowM, h]))
  have hbi : Function.Injective b := by
    have h3 : Function.Injective fun o : Option κ => (o.elim j f : limDir p 𝓤 a) := by
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some y => exact absurd hxy (hjf y)
      | some x =>
        cases y with
        | none => exact absurd hxy.symm (hjf x)
        | some y => exact congrArg some (hfi hxy)
    exact Subtype.val_injective.comp h3
  obtain ⟨O, -, ⟨R, hRO⟩, hO⟩ := exists_strict (a := b) (f := some) hfb (j := none) hβ hk₀
  obtain ⟨hR, hlt⟩ := hO R hRO
  obtain ⟨ε₀, hε₀, d, hd, hgap⟩ := exists_gap (isCompact_poly hR) (convex_poly R b)
    (zero_mem_poly R b) hlt
  have e1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x y : Option κ, x ≠ y → 2 * ε < dist (b x) (b y) := by
    refine Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun y => ?_
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ h => absurd hxy h
    · have h3 : 0 < dist (b x) (b y) := dist_pos.2 fun h => hxy (hbi h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos h3))] with ε hε _
      have : ε < dist (b x) (b y) / 2 := hε
      linarith
  have hC : 0 < 1 + ∑ j, (R j)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (inv_pos.2 (hR j)).le)
  have e2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * ε * (1 + ∑ j, (R j)⁻¹) ≤ ε₀ := by
    have h3 : 0 < ε₀ / (2 * (1 + ∑ j, (R j)⁻¹)) := by positivity
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h3)] with ε hε
    have h4 : ε < ε₀ / (2 * (1 + ∑ j, (R j)⁻¹)) := hε
    rw [lt_div_iff₀ (by positivity)] at h4
    linarith
  obtain ⟨ε, ⟨he1, he2⟩, hε⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  choose μs hμs0 hμs using fun o => (hbS o).2 ε hε
  obtain ⟨o₀, ho₀⟩ := Finite.exists_min μs
  set μ := μs o₀
  have hμ0 : 0 < μ := hμs0 o₀
  set L : ℝ := Real.exp (-(M * (ε⁻¹ ^ p + ∑ j, R j ^ p))) *
      ∏ j, (1 - Real.exp (-(μ * (R j ^ p - (R j / (1 + ε)) ^ p)))) with hL
  have hL0 : 0 < L := by
    refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun j _ => ?_)
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    refine mul_pos hμ0 (sub_pos.2 ?_)
    exact Real.rpow_lt_rpow (div_pos (hR j) (by linarith)).le
      (div_lt_self (hR j) (by linarith)) hpq.pos
  set D : ℝ≥0∞ := ENNReal.ofReal ((p - 1) ^ Fintype.card κ) * (ENNReal.ofReal L * d) with hDdef
  have hD : D ≠ 0 := by
    refine mul_ne_zero ?_ (mul_ne_zero ?_ hd)
    · have := pow_pos (sub_pos.2 hpq.lt) (Fintype.card κ)
      simpa using this
    · simpa using hL0
  have hc0 := cst_ne_zero (κ := κ) hpq
  have hct := cst_ne_top (κ := κ) hpq
  refine ⟨D / cst κ p q, ENNReal.div_ne_zero.2 ⟨hD, hct⟩, ?_⟩
  filter_upwards [hM, Filter.eventually_all.2 hμs] with k hk hk2
  let c : Fin (N k) → Option (Option κ) := fun i =>
    if h : ∃ o, dir (a k i) ∈ ball (b o) ε then some h.choose else none
  have hc1 : ∀ i o, c i = some o → dist (dir (a k i)) (b o) ≤ ε := by
    intro i o h
    by_cases h3 : ∃ o, dir (a k i) ∈ ball (b o) ε
    · simp only [c, dif_pos h3, Option.some.injEq] at h
      have h4 := h3.choose_spec
      rw [h] at h4
      exact (mem_ball.1 h4).le
    · simp only [c, dif_neg h3] at h
      exact absurd h (by simp)
  have hc2 : ∀ i o, dir (a k i) ∈ ball (b o) ε → c i = some o := by
    intro i o h
    have h3 : ∃ o, dir (a k i) ∈ ball (b o) ε := ⟨o, h⟩
    simp only [c, dif_pos h3, Option.some.injEq]
    by_contra h5
    have h4 := mem_ball.1 h3.choose_spec
    have h6 := he1 _ _ h5
    have h7 := dist_triangle_left (b h3.choose) (b o) (dir (a k i))
    have h8 := mem_ball.1 h
    linarith
  have hlaw := law_event_ge hpq.pos hR hε (c := c) hμ0.le hk fun o => by
    refine (ho₀ o).trans ((hk2 o).trans (Finset.sum_le_sum fun i _ => ?_))
    have hw : 0 ≤ ‖a k i‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
    by_cases h : dir (a k i) ∈ ball (b o) ε
    · rw [indicator_of_mem h, if_pos (hc2 i o h), Pi.one_apply, mul_one]
    · rw [indicator_of_notMem h, mul_zero]
      split_ifs
      · exact hw
      · exact le_rfl
  have hdef := deficit_ge hpq (a k) (d := d)
    (measurableSet_event c (thB R ε c (a k)) (thG R ε c (a k)) Finset.univ) fun r hr hr0 =>
      hgap _ (isCompact_poly hr0) (convex_poly _ _) (zero_mem_poly _ _)
        ((close_of_event hR hε hc1 hr0 hr).mono he2)
  have h3 : cst κ p q * (volume (lqBody q 1 (dbl (a k))) + D / cst κ p q) ≤
      cst κ p q * (2 ^ Fintype.card κ * volume (lqBody q 1 (a k))) := by
    rw [mul_add, ENNReal.mul_div_cancel hc0 hct, mul_left_comm, hDdef]
    refine le_trans ?_ hdef
    gcongr
  exact (ENNReal.mul_le_mul_iff_right hc0 hct).1 h3

/-- **Equality cases.** Equality holds for an asymmetric `L_p`-zonoid, `1 < p < ∞`, exactly if it has
volume zero or is a linear image of the positive part of the unit ball of `ℓ_q`. -/
theorem volume_firey_eq_iff [DecidableEq κ] (hpq : p.HolderConjugate q) {Z : Set (κ → ℝ)}
    (hZ : IsZonoid p Z) :
    volume (firey p Z (-Z)) = 2 ^ Fintype.card κ * volume Z ↔
      volume Z = 0 ∨ ∃ T : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ), Z = T '' posBall q κ := by
  constructor
  swap
  · rintro (h | ⟨T, rfl⟩)
    · have := volume_firey_neg_le hpq.lt hZ
      rw [h, mul_zero] at this ⊢
      exact le_antisymm this (zero_le)
    · exact volume_firey_image hpq T
  intro h
  by_cases hv : volume Z = 0
  · exact Or.inl hv
  have h0 := hZ.zero_mem
  have hconv := hZ.convex
  obtain ⟨hc, N, a, hlim⟩ := hZ
  obtain ⟨M, hD⟩ := exists_limData (𝓤 := Ultrafilter.of atTop) hpq hc h0 hlim
    (Ultrafilter.of_le _)
  have hspan : Submodule.span ℝ (limDir p (Ultrafilter.of atTop) a) = ⊤ := by
    by_contra hs; exact hv (volume_zero_of_span hc hpq.pos hD hs)
  by_cases hS : Simplicial (Subtype.val : limDir p (Ultrafilter.of atTop) a → κ → ℝ)
  · obtain ⟨b, hb⟩ := eq_zonotope_of_simplicial hc hconv ⟨0, h0⟩ hpq.pos hD hS
    rw [hb] at h ⊢
    exact (volume_firey_zonotope_eq_iff hpq b).1 h
  exfalso
  obtain ⟨d, hd, hdef⟩ := exists_deficit hpq hD.bound (exists_det_of_span hspan) hS
  have hK : ∀ k, IsCompact (zonotope p (a k)) := fun k => by
    rw [zonotope_eq hpq]; exact isCompact_lqBody hpq.symm.pos _
  have h1 := volume_firey_le_liminf hpq.lt.le hc h0 hK (fun k => zero_mem_zonotope _ _) hlim
  have h2 := limsup_volume_le hc hlim
  set n := Fintype.card κ
  have h2n : (2 : ℝ≥0∞) ^ n ≠ 0 := by simp
  have h2t : (2 : ℝ≥0∞) ^ n ≠ ∞ := by finiteness
  have hZt : volume Z ≠ ∞ := hc.measure_lt_top.ne
  set d2 := min d 1
  have hd2 : d2 ≠ 0 := (lt_min (pos_iff_ne_zero.2 hd) one_pos).ne'
  have hd2t : d2 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hh : d2 / 2 ≠ 0 := by simp [hd2]
  have hV : volume (firey p Z (-Z)) ≠ 0 := by rw [h]; exact mul_ne_zero h2n hv
  have hVt : volume (firey p Z (-Z)) ≠ ∞ := by rw [h]; exact ENNReal.mul_ne_top h2t hZt
  have a1 := eventually_lt_of_lt_liminf ((ENNReal.sub_lt_self hVt hV hh).trans_le h1)
  have a2 := eventually_lt_of_limsup_lt (h2.trans_lt (ENNReal.lt_add_right hZt
    (ENNReal.div_ne_zero.2 ⟨hh, h2t⟩ : d2 / 2 / 2 ^ n ≠ 0)))
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := (((a1.and a2).filter_mono (Ultrafilter.of_le _)).and hdef).exists
  rw [firey_zonotope hpq] at hk1
  rw [zonotope_eq hpq] at hk2
  have b1 := tsub_le_iff_right.1 hk1.le
  have b2 := (ENNReal.mul_lt_mul_iff_right h2n h2t).2 hk2
  rw [mul_add, ENNReal.mul_div_cancel h2n h2t, ← h] at b2
  have b3 : volume (lqBody q 1 (dbl (a k))) + d2 ≤ 2 ^ n * volume (lqBody q 1 (a k)) :=
    le_trans (by gcongr; exact min_le_left _ _) hk3
  have b4 : volume (firey p Z (-Z)) + d2 / 2 ≤ volume (lqBody q 1 (dbl (a k))) + d2 := by
    calc _ ≤ volume (lqBody q 1 (dbl (a k))) + d2 / 2 + d2 / 2 := by gcongr
      _ = _ := by rw [add_assoc, ENNReal.add_halves]
  exact absurd (b3.trans_lt (b2.trans_le b4)) (lt_irrefl _)

end LpZonoid

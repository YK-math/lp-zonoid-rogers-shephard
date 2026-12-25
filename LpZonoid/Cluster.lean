module

public import LpZonoid.Gap
public import LpZonoid.Forms
public import LpZonoid.Endpoints

@[expose] public section

/-!
# Clustering of the directions along an ultrafilter
-/

open MeasureTheory Set Matrix Filter Topology Metric
open scoped ENNReal

namespace LpZonoid

variable {κ m : Type*} [Fintype κ] [Fintype m]

theorem hp_eq_dir {p : ℝ} (a : m → κ → ℝ) (u : κ → ℝ) :
    hp p a u = ∑ i, ‖a i‖ ^ p * max (u ⬝ᵥ dir (a i)) 0 ^ p := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← norm_smul_dir (a i), dotProduct_smul, smul_eq_mul]
  exact max_smul_rpow (norm_nonneg _)

theorem norm_rpow_le {p : ℝ} (hp : 0 < p) [DecidableEq κ] (x : κ → ℝ) :
    ‖x‖ ^ p ≤ ∑ l, (max (Pi.single l 1 ⬝ᵥ x) 0 ^ p + max (-Pi.single l 1 ⬝ᵥ x) 0 ^ p) := by
  simp only [neg_dotProduct, single_one_dotProduct]
  set s := ∑ l, (max (x l) 0 ^ p + max (-x l) 0 ^ p) with hs
  have hnn : ∀ l, 0 ≤ max (x l) 0 ^ p + max (-x l) 0 ^ p := fun l =>
    add_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (le_max_right _ _) _)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun l _ => hnn l
  have h1 : ‖x‖ ≤ s ^ p⁻¹ := by
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hs0 _)).2 fun l => ?_
    rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hs0 hp]
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => max (x l) 0 ^ p + max (-x l) 0 ^ p)
      (fun l _ => hnn l) (Finset.mem_univ l))
    rw [Real.norm_eq_abs]
    rcases le_total (x l) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_left (by linarith : 0 ≤ -x l)]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (le_max_right _ _) _)
    · rw [abs_of_nonneg h, max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (le_max_right _ _) _)
  exact (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hs0 hp).1 h1

theorem total_le {p : ℝ} (hp0 : 0 < p) [DecidableEq κ] (a : m → κ → ℝ) :
    ∑ i, ‖a i‖ ^ p ≤ ∑ l, (hp p a (Pi.single l 1) + hp p a (-Pi.single l 1)) := by
  refine (Finset.sum_le_sum fun i _ => norm_rpow_le hp0 (a i)).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  simp only [hp, Finset.sum_add_distrib]

theorem exists_ultralimit {𝓤 : Ultrafilter ℕ} {f : ℕ → ℝ} {B : ℝ}
    (h : ∀ᶠ k in (𝓤 : Filter ℕ), f k ∈ Icc 0 B) :
    ∃ L, 0 ≤ L ∧ Tendsto f 𝓤 (𝓝 L) := by
  obtain ⟨L, hL, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).ultrafilter_le_nhds' (𝓤.map f) h
  exact ⟨L, hL.1, h1⟩

/-- The directions near which mass persists along the ultrafilter. -/
def limDir (p : ℝ) (𝓤 : Ultrafilter ℕ) {N : ℕ → ℕ} (a : (k : ℕ) → Fin (N k) → κ → ℝ) :
    Set (κ → ℝ) :=
  {θ | ‖θ‖ = 1 ∧ ∀ ε > 0, ∃ μ > 0, ∀ᶠ k in (𝓤 : Filter ℕ), μ ≤ mass p (a k) (ball θ ε)}

variable {p : ℝ} {𝓤 : Ultrafilter ℕ} {N : ℕ → ℕ} {a : (k : ℕ) → Fin (N k) → κ → ℝ} {M : ℝ}

theorem tendsto_integral_zero (hp : 0 < p) (hM0 : 0 ≤ M)
    (hM : ∀ᶠ k in (𝓤 : Filter ℕ), ∑ i, ‖a k i‖ ^ p ≤ M) {g : (κ → ℝ) → ℝ} (hg : Continuous g)
    (hg0 : ∀ θ, 0 ≤ g θ) (hgS : ∀ θ ∈ limDir p 𝓤 a, g θ = 0) :
    Tendsto (fun k => ∑ i, ‖a k i‖ ^ p * g (dir (a k i))) 𝓤 (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set ε := δ / (M + 2) with hεdef
  have hε : 0 < ε := by positivity
  have hεδ : ε * (M + 1) < δ := by
    rw [hεdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  obtain ⟨G, hG⟩ := ((isCompact_sphere (0 : κ → ℝ) 1).image hg).bddAbove
  have hG' : ∀ θ : κ → ℝ, ‖θ‖ = 1 → g θ ≤ max G 0 := fun θ hθ =>
    (hG ⟨θ, by simpa using hθ, rfl⟩).trans (le_max_left _ _)
  set G' := max G 0
  have hG0 : 0 ≤ G' := le_max_right _ _
  set K := sphere (0 : κ → ℝ) 1 ∩ {θ | ε ≤ g θ}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_le continuous_const hg)
  have h1 : ∀ θ : κ → ℝ, ∃ e > 0, θ ∈ K → ∀ μ > 0, ∀ᶠ k in (𝓤 : Filter ℕ),
      mass p (a k) (ball θ e) < μ := by
    intro θ
    by_cases hθ : θ ∈ K
    · have h2 : θ ∉ limDir p 𝓤 a := fun h => by
        have h3 := hθ.2; rw [mem_ofPred_eq, hgS θ h] at h3; linarith
      simp only [limDir, mem_ofPred_eq, not_and] at h2
      have h3 := h2 (by simpa using hθ.1)
      push Not at h3
      obtain ⟨e, he, h4⟩ := h3
      refine ⟨e, he, fun _ μ hμ => ?_⟩
      exact h4 μ hμ
    · exact ⟨1, one_pos, fun h => absurd h hθ⟩
  choose e he hmass using h1
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun θ => ball θ (e θ))
    fun θ _ => ball_mem_nhds θ (he θ)
  set μ := ε / ((G' + 1) * (t.card + 1)) with hμdef
  have hμ : 0 < μ := by positivity
  have h2 : ∀ᶠ k in (𝓤 : Filter ℕ), ∀ θ ∈ t, mass p (a k) (ball θ (e θ)) < μ :=
    (Filter.eventually_all_finset t).2 fun θ hθ => hmass θ (htK θ hθ) μ hμ
  filter_upwards [hM, h2] with k hk1 hk2
  have hnn : 0 ≤ ∑ i, ‖a k i‖ ^ p * g (dir (a k i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg0 _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have h3 : ∀ i, ‖a k i‖ ^ p * g (dir (a k i)) ≤ ‖a k i‖ ^ p * ε +
      ∑ θ ∈ t, G' * (‖a k i‖ ^ p * (ball θ (e θ)).indicator 1 (dir (a k i))) := by
    intro i
    have hw : 0 ≤ ‖a k i‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
    have hterm : ∀ θ, 0 ≤ G' * (‖a k i‖ ^ p * (ball θ (e θ)).indicator 1 (dir (a k i))) :=
      fun θ => mul_nonneg hG0 (mul_nonneg hw (indicator_nonneg (fun _ _ => zero_le_one) _))
    by_cases h0 : a k i = 0
    · rw [h0, norm_zero, Real.zero_rpow hp.ne']; simp
    have hs : ‖dir (a k i)‖ = 1 := norm_dir h0
    by_cases hi : ε ≤ g (dir (a k i))
    · obtain ⟨θ, hθt, hθ⟩ := mem_iUnion₂.1 (ht ⟨by simpa using hs, hi⟩)
      have h4 := Finset.single_le_sum (f := fun θ =>
        G' * (‖a k i‖ ^ p * (ball θ (e θ)).indicator 1 (dir (a k i)))) (fun θ _ => hterm θ) hθt
      rw [indicator_of_mem hθ, Pi.one_apply, mul_one] at h4
      calc _ ≤ ‖a k i‖ ^ p * G' := mul_le_mul_of_nonneg_left (hG' _ hs) hw
        _ = G' * ‖a k i‖ ^ p := mul_comm _ _
        _ ≤ _ := h4.trans (le_add_of_nonneg_left (mul_nonneg hw hε.le))
    · refine (mul_le_mul_of_nonneg_left (not_le.1 hi).le hw).trans ?_
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun θ _ => hterm θ)
  calc _ ≤ ∑ i, (‖a k i‖ ^ p * ε +
        ∑ θ ∈ t, G' * (‖a k i‖ ^ p * (ball θ (e θ)).indicator 1 (dir (a k i)))) :=
        Finset.sum_le_sum fun i _ => h3 i
    _ = (∑ i, ‖a k i‖ ^ p) * ε + ∑ θ ∈ t, G' * mass p (a k) (ball θ (e θ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_mul]
        simp only [mass, Finset.mul_sum]
    _ ≤ M * ε + ∑ θ ∈ t, G' * μ := by
        refine add_le_add (mul_le_mul_of_nonneg_right hk1 hε.le) (Finset.sum_le_sum fun θ hθ => ?_)
        exact mul_le_mul_of_nonneg_left (hk2 θ hθ).le hG0
    _ ≤ M * ε + ε := by
        have : ∑ θ ∈ t, G' * μ ≤ ε := by
          rw [Finset.sum_const, nsmul_eq_mul, hμdef]
          have h5 : (t.card : ℝ) * (G' * (ε / ((G' + 1) * (t.card + 1)))) =
              ε * ((t.card / (t.card + 1)) * (G' / (G' + 1))) := by field_simp
          rw [h5]
          refine mul_le_of_le_one_right hε.le (mul_le_one₀ ?_ (by positivity) ?_)
          · rw [div_le_one (by positivity)]; linarith
          · rw [div_le_one (by positivity)]; linarith
        linarith
    _ = ε * (M + 1) := by ring
    _ < δ := hεδ

/-- The signed version. -/
theorem tendsto_integral_zero' (hp : 0 < p) (hM0 : 0 ≤ M)
    (hM : ∀ᶠ k in (𝓤 : Filter ℕ), ∑ i, ‖a k i‖ ^ p ≤ M) {g : (κ → ℝ) → ℝ} (hg : Continuous g)
    (hgS : ∀ θ ∈ limDir p 𝓤 a, g θ = 0) :
    Tendsto (fun k => ∑ i, ‖a k i‖ ^ p * g (dir (a k i))) 𝓤 (𝓝 0) := by
  refine squeeze_zero_norm (fun k => ?_) (tendsto_integral_zero hp hM0 hM hg.abs
    (fun _ => abs_nonneg _) fun θ hθ => by rw [hgS θ hθ, abs_zero])
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- Data describing a zonoid as a limit along an ultrafilter. -/
structure LimData (p : ℝ) (Z : Set (κ → ℝ)) (𝓤 : Ultrafilter ℕ) {N : ℕ → ℕ}
    (a : (k : ℕ) → Fin (N k) → κ → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound : ∀ᶠ k in (𝓤 : Filter ℕ), ∑ i, ‖a k i‖ ^ p ≤ M
  supp_nonneg : ∀ u, 0 ≤ supp Z u
  lim : ∀ u, Tendsto (fun k => hp p (a k) u) 𝓤 (𝓝 (supp Z u ^ p))

theorem exists_limData {q : ℝ} (hpq : p.HolderConjugate q) {Z : Set (κ → ℝ)} (hZ : IsCompact Z)
    (h0 : (0 : κ → ℝ) ∈ Z)
    (hlim : Tendsto (fun k => hausdorffEDist (zonotope p (a k)) Z) atTop (𝓝 0))
    (h𝓤 : (𝓤 : Filter ℕ) ≤ atTop) : ∃ M, LimData p Z 𝓤 a M := by
  classical
  have h1 : ∀ u, Tendsto (fun k => hp p (a k) u) atTop (𝓝 (supp Z u ^ p)) := by
    intro u
    have h2 := (tendsto_supp hZ ⟨0, h0⟩ (fun k => by
      rw [zonotope_eq hpq]; exact isCompact_lqBody hpq.symm.pos _)
      (fun k => ⟨0, zero_mem_zonotope p (a k)⟩) hlim u).rpow_const (p := p) (Or.inr hpq.pos.le)
    refine h2.congr fun k => ?_
    rw [zonotope_eq hpq, supp_lqBody hpq, ← Real.rpow_mul (hp_nonneg _ _ _),
      inv_mul_cancel₀ hpq.pos.ne', Real.rpow_one]
  have hs : ∀ u, 0 ≤ supp Z u := LpZonoid.supp_nonneg hZ h0
  set L := ∑ l : κ, (supp Z (Pi.single l 1) ^ p + supp Z (-Pi.single l 1) ^ p)
  have hL : 0 ≤ L := Finset.sum_nonneg fun l _ =>
    add_nonneg (Real.rpow_nonneg (hs _) _) (Real.rpow_nonneg (hs _) _)
  have h3 : Tendsto (fun k => ∑ l, (hp p (a k) (Pi.single l 1) + hp p (a k) (-Pi.single l 1)))
      atTop (𝓝 L) := tendsto_finsetSum _ fun l _ => (h1 _).add (h1 _)
  refine ⟨L + 1, by linarith, h𝓤 ?_, hs, fun u => (h1 u).mono_left h𝓤⟩
  filter_upwards [h3.eventually_lt_const (show L < L + 1 by linarith)] with k hk
  exact (total_le hpq.pos _).trans hk.le

theorem exists_det_of_span [DecidableEq κ] {S : Set (κ → ℝ)} (h : Submodule.span ℝ S = ⊤) :
    ∃ f : κ → S, (rowM (Subtype.val : S → κ → ℝ) f).det ≠ 0 := by
  let B := Module.Basis.ofSpan h.ge
  let e := B.indexEquiv (Pi.basisFun ℝ κ)
  refine ⟨fun k => ⟨B (e.symm k), Module.Basis.ofSpan_subset h.ge ⟨_, rfl⟩⟩, ?_⟩
  have h1 : LinearIndependent ℝ fun k => B (e.symm k) :=
    B.linearIndependent.comp _ e.symm.injective
  exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 h1))

/-- If the limit directions do not span, the zonoid has volume zero. -/
theorem volume_zero_of_span {Z : Set (κ → ℝ)} (hZ : IsCompact Z) (hp : 0 < p)
    (hD : LimData p Z 𝓤 a M) (h : Submodule.span ℝ (limDir p 𝓤 a) ≠ ⊤) : volume Z = 0 := by
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  obtain ⟨u, hu⟩ := exists_dot (LinearMap.toContinuousLinearMap f)
  have hu' : ∀ x, f x = u ⬝ᵥ x := hu
  have h1 : ∀ θ ∈ limDir p 𝓤 a, u ⬝ᵥ θ = 0 := fun θ hθ => by
    rw [← hu']; exact hle (Submodule.subset_span hθ)
  have h2 : ∀ v, (∀ θ ∈ limDir p 𝓤 a, v ⬝ᵥ θ = 0) → supp Z v = 0 := by
    intro v hv
    have h3 := tendsto_integral_zero' (a := a) hp hD.nonneg hD.bound
      (g := fun θ => max (v ⬝ᵥ θ) 0 ^ p)
      (((continuous_const.dotProduct continuous_id).max continuous_const).rpow_const
        fun _ => Or.inr hp.le)
      (fun θ hθ => by simp [hv θ hθ, Real.zero_rpow hp.ne'])
    have h4 := tendsto_nhds_unique (hD.lim v) (h3.congr fun k => (hp_eq_dir (a k) v).symm)
    exact (Real.rpow_eq_zero (hD.supp_nonneg v) hp.ne').1 h4
  have h5 : Z ⊆ (LinearMap.ker f : Set (κ → ℝ)) := by
    intro x hx
    have h6 := le_supp hZ hx u
    have h7 := le_supp hZ hx (-u)
    rw [h2 u h1] at h6
    rw [h2 (-u) fun θ hθ => by rw [neg_dotProduct, h1 θ hθ, neg_zero], neg_dotProduct] at h7
    rw [SetLike.mem_coe, LinearMap.mem_ker, hu']
    linarith
  exact measure_mono_null h5 (Measure.addHaar_submodule _ _ fun h => hf (LinearMap.ker_eq_top.1 h))

/-- If the limit directions are a basis, the zonoid is generated by finitely many vectors. -/
theorem eq_zonotope_of_simplicial [DecidableEq κ] {Z : Set (κ → ℝ)} (hZ : IsCompact Z)
    (hZc : Convex ℝ Z) (hZn : Z.Nonempty) (hp0 : 0 < p) (hD : LimData p Z 𝓤 a M)
    (h : Simplicial (Subtype.val : limDir p 𝓤 a → κ → ℝ)) :
    ∃ b : κ → κ → ℝ, Z = zonotope p b := by
  classical
  obtain ⟨f, hf, hi⟩ := h
  set θ : κ → κ → ℝ := fun k => (f k : κ → ℝ) with hθdef
  have h1 : ∀ x ∈ limDir p 𝓤 a, ∃ k, x = θ k := by
    intro x hx
    rcases hi ⟨x, hx⟩ with h | ⟨k, t, ht, h⟩
    · have h2 := hx.1; simp only at h; rw [h, norm_zero] at h2; exact absurd h2 zero_ne_one
    · refine ⟨k, ?_⟩
      have h2 := hx.1
      simp only at h
      rw [h, norm_smul, (f k).2.1, mul_one, Real.norm_of_nonneg ht] at h2
      rw [h, h2, one_smul]
  have hf' : (rowM θ id).det ≠ 0 := hf
  let d : κ → κ → ℝ := fun k => dual θ (fun i => if i = k then 1 else 0) id
  have hd : ∀ k l, d k ⬝ᵥ θ l = if l = k then 1 else 0 := by
    intro k l
    exact dual_dot (R := fun i => if i = k then (1 : ℝ) else 0) hf' l
  have h2 : ∀ k, ∃ W, 0 ≤ W ∧
      Tendsto (fun n => ∑ i, ‖a n i‖ ^ p * |d k ⬝ᵥ dir (a n i)|) 𝓤 (𝓝 W) := by
    intro k
    refine exists_ultralimit (B := M * oneNorm (d k)) (hD.bound.mono fun n hn => ⟨?_, ?_⟩)
    · exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)
    · refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (?_ : _ ≤ oneNorm (d k)) (Real.rpow_nonneg (norm_nonneg _) _)) ?_
      · have hN := oneNorm_nonneg (d k)
        have e1 := norm_dir_le (a n i)
        have e2 := dot_le_norm (d k) (dir (a n i))
        have e3 := dot_le_norm (d k) (-dir (a n i))
        rw [dotProduct_neg, norm_neg] at e3
        have e4 := mul_le_of_le_one_right hN e1
        rw [abs_le]; constructor <;> linarith
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hn (oneNorm_nonneg _)
  choose W hW0 hW using h2
  have h3 : ∀ u, supp Z u ^ p = ∑ k, W k * max (u ⬝ᵥ θ k) 0 ^ p := by
    intro u
    let g : (κ → ℝ) → ℝ := fun x =>
      max (u ⬝ᵥ x) 0 ^ p - ∑ k, |d k ⬝ᵥ x| * max (u ⬝ᵥ θ k) 0 ^ p
    have hg : Continuous g := by
      refine Continuous.sub ?_ (continuous_finsetSum _ fun k _ =>
        ((continuous_const.dotProduct continuous_id).abs).mul continuous_const)
      exact ((continuous_const.dotProduct continuous_id).max continuous_const).rpow_const
        fun _ => Or.inr hp0.le
    have hgS : ∀ x ∈ limDir p 𝓤 a, g x = 0 := by
      intro x hx
      obtain ⟨l, rfl⟩ := h1 x hx
      simp only [g, hd]
      rw [Finset.sum_eq_single l]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h4 := tendsto_integral_zero' (a := a) hp0 hD.nonneg hD.bound hg hgS
    have h5 := h4.add (tendsto_finsetSum Finset.univ fun k _ =>
      (hW k).mul_const (max (u ⬝ᵥ θ k) 0 ^ p))
    rw [zero_add] at h5
    refine tendsto_nhds_unique (hD.lim u) (h5.congr fun n => ?_)
    rw [hp_eq_dir]
    simp only [g, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := κ))]
    simp only [mul_assoc, sub_add_cancel]
  refine ⟨fun k => (W k) ^ p⁻¹ • θ k, ?_⟩
  have h4 : ∀ u, ∑ k, max (u ⬝ᵥ ((W k) ^ p⁻¹ • θ k)) 0 ^ p = supp Z u ^ p := by
    intro u
    rw [h3]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_smul, smul_eq_mul, max_smul_rpow (Real.rpow_nonneg (hW0 k) _),
      ← Real.rpow_mul (hW0 k), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  conv_lhs => rw [eq_of_supp hZ hZc hZn]
  simp only [zonotope, h4]
  ext x
  refine forall_congr' fun u => ?_
  rw [← Real.rpow_mul (hD.supp_nonneg u), mul_inv_cancel₀ hp0.ne', Real.rpow_one]

end LpZonoid

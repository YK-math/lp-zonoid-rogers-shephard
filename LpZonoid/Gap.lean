module

public import LpZonoid.Event
public import LpZonoid.Equality
public import LpZonoid.Limit

@[expose] public section

/-!
# A quantitative gap for families with mass near a non-simplicial set of directions
-/

open MeasureTheory Set Matrix Filter Topology Metric
open scoped ENNReal

namespace LpZonoid

variable {κ m J : Type*} [Fintype κ] [Fintype m] [Fintype J]

/-- The direction of a vector. -/
noncomputable def dir (x : κ → ℝ) : κ → ℝ := ‖x‖⁻¹ • x

theorem norm_smul_dir (x : κ → ℝ) : ‖x‖ • dir x = x := by
  by_cases h : x = 0
  · simp [h]
  · rw [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

theorem norm_dir {x : κ → ℝ} (h : x ≠ 0) : ‖dir x‖ = 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem norm_dir_le (x : κ → ℝ) : ‖dir x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h, dir]
  · exact (norm_dir h).le

theorem near_of_gen {R : m → ℝ} (hR : ∀ i, 0 < R i) {b : m → κ → ℝ} {K : Set (κ → ℝ)}
    (hK : Convex ℝ K) (h0 : (0 : κ → ℝ) ∈ K) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, ∃ y ∈ K, dist ((R i)⁻¹ • b i) y ≤ δ) : ∀ x ∈ poly R b, ∃ y ∈ K, dist x y ≤ δ := by
  have hc : Convex ℝ {x | ∃ y ∈ K, dist x y ≤ δ} := by
    rintro x ⟨x', hx', h1⟩ y ⟨y', hy', h2⟩ r s hr hs hrs
    refine ⟨_, hK hx' hy' hr hs hrs, ?_⟩
    calc _ ≤ dist (r • x) (r • x') + dist (s • y) (s • y') := dist_add_add_le _ _ _ _
      _ = r * dist x x' + s * dist y y' := by
          rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs]
      _ ≤ r * δ + s * δ := by gcongr
      _ = _ := by rw [← add_mul, hrs, one_mul]
  exact fun x hx => poly_subset hR hc ⟨0, h0, by simpa using hδ⟩ h hx

theorem dist_ray {θ b : κ → ℝ} (hθ : ‖θ‖ ≤ 1) {ε ρ s : ℝ} (hb : dist θ b ≤ ε)
    (hs : 0 ≤ s) (h : |ρ - s| ≤ ε * s) : dist (ρ • θ) (s • b) ≤ 2 * ε * s := by
  have e : ρ • θ - s • b = (ρ - s) • θ + s • (θ - b) := by module
  rw [dist_eq_norm] at hb ⊢
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hs]
  have h1 : |ρ - s| * ‖θ‖ ≤ ε * s :=
    (mul_le_of_le_one_right (abs_nonneg _) hθ).trans h
  have h2 : s * ‖θ - b‖ ≤ s * ε := mul_le_mul_of_nonneg_left hb hs
  linarith

/-- The upper thresholds. -/
noncomputable def thB (R : J → ℝ) (ε : ℝ) (c : m → Option J) (a : m → κ → ℝ) (i : m) : ℝ :=
  ‖a i‖ * (c i).elim ε⁻¹ R

/-- The lower thresholds. -/
noncomputable def thG (R : J → ℝ) (ε : ℝ) (c : m → Option J) (a : m → κ → ℝ) (i : m) : ℝ :=
  ‖a i‖ * (c i).elim ε⁻¹ fun j => R j / (1 + ε)

theorem close_of_event {R : J → ℝ} (hR : ∀ j, 0 < R j) {b : J → κ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {c : m → Option J} {a : m → κ → ℝ} (hc : ∀ i j, c i = some j → dist (dir (a i)) (b j) ≤ ε)
    {r : m → ℝ} (hr : ∀ i, 0 < r i)
    (h : r ∈ event c (thB R ε c a) (thG R ε c a) Finset.univ) :
    Close (2 * ε * (1 + ∑ j, (R j)⁻¹)) (poly r a) (poly R b) := by
  have hC : ∀ j, (R j)⁻¹ ≤ 1 + ∑ j, (R j)⁻¹ := fun j => by
    have := Finset.single_le_sum (f := fun j => (R j)⁻¹) (fun j _ => (inv_pos.2 (hR j)).le)
      (Finset.mem_univ j)
    linarith
  have hC1 : 1 ≤ 1 + ∑ j, (R j)⁻¹ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (inv_pos.2 (hR j)).le)
  have hg : ∀ i, (r i)⁻¹ • a i = (‖a i‖ / r i) • dir (a i) := fun i => by
    rw [div_eq_inv_mul, ← smul_smul, norm_smul_dir]
  have hup : ∀ i j, c i = some j → ‖a i‖ / r i ≤ (R j)⁻¹ + ε * (R j)⁻¹ := by
    intro i j hij
    have h1 := h.1 i
    simp only [thG, hij, Option.elim] at h1
    rw [div_le_iff₀ (hr i)]
    have h2 : 0 < 1 + ε := by linarith
    have h3 := hR j
    calc ‖a i‖ = ((R j)⁻¹ + ε * (R j)⁻¹) * (‖a i‖ * (R j / (1 + ε))) := by field_simp
      _ ≤ _ := by gcongr
  have hnn : 0 ≤ 2 * ε * (1 + ∑ j, (R j)⁻¹) := by positivity
  constructor
  · refine near_of_gen hr (convex_poly R b) (zero_mem_poly R b) hnn fun i => ?_
    rw [hg]
    have hρ0 : 0 ≤ ‖a i‖ / r i := div_nonneg (norm_nonneg _) (hr i).le
    cases hi : c i with
    | none =>
      refine ⟨0, zero_mem_poly R b, ?_⟩
      have h1 := h.1 i
      simp only [thG, hi, Option.elim] at h1
      have h2 : ‖a i‖ / r i ≤ ε := by
        rw [div_le_iff₀ (hr i)]
        calc ‖a i‖ = ε * (‖a i‖ * ε⁻¹) := by field_simp
          _ ≤ _ := by gcongr
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρ0]
      calc _ ≤ ε * 1 := mul_le_mul h2 (norm_dir_le _) (norm_nonneg _) hε.le
        _ ≤ _ := by nlinarith
    | some j =>
      have hs := inv_pos.2 (hR j)
      rcases le_total (‖a i‖ / r i) (R j)⁻¹ with h1 | h1
      · refine ⟨(‖a i‖ / r i) • b j, ?_, ?_⟩
        · have h2 := (convex_poly R b).smul_mem_of_zero_mem (zero_mem_poly R b)
            (vertex_mem hR b j) (t := ‖a i‖ / r i * R j)
            ⟨mul_nonneg hρ0 (hR j).le, by
              calc _ ≤ (R j)⁻¹ * R j := by have := (hR j).le; gcongr
                _ = 1 := inv_mul_cancel₀ (hR j).ne'⟩
          rwa [smul_smul, mul_assoc, mul_inv_cancel₀ (hR j).ne', mul_one] at h2
        · refine (dist_ray (norm_dir_le _) (hc i j hi) hρ0 (by simp; positivity)).trans ?_
          have := h1.trans (hC j)
          gcongr
      · refine ⟨_, vertex_mem hR b j, ?_⟩
        refine (dist_ray (norm_dir_le _) (hc i j hi) hs.le ?_).trans ?_
        · rw [abs_of_nonneg (by linarith)]; linarith [hup i j hi]
        · have := hC j
          gcongr
  · refine near_of_gen hR (convex_poly r a) (zero_mem_poly r a) hnn fun j => ?_
    obtain ⟨i, hi, h1⟩ := h.2 j (Finset.mem_univ _)
    refine ⟨_, vertex_mem hr a i, ?_⟩
    rw [hg, dist_comm]
    refine (dist_ray (norm_dir_le _) (hc i j hi) (inv_pos.2 (hR j)).le ?_).trans ?_
    · simp only [thB, hi, Option.elim] at h1
      have h2 : (R j)⁻¹ ≤ ‖a i‖ / r i := by
        rw [le_div_iff₀ (hr i), inv_mul_le_iff₀ (hR j), mul_comm]; exact h1.le
      rw [abs_of_nonneg (by linarith)]; linarith [hup i j hi]
    · have := hC j
      gcongr

/-- The deficit is at least the probability of an event times the deficit on the event. -/
theorem deficit_ge {p q : ℝ} (hpq : p.HolderConjugate q) (a : m → κ → ℝ) {Ev : Set (m → ℝ)}
    (hE : MeasurableSet Ev) {d : ℝ≥0∞}
    (h : ∀ r ∈ Ev, (∀ i, 0 < r i) →
      volume (symHull (poly r a)) + d ≤ 2 ^ Fintype.card κ * volume (poly r a)) :
    cst κ p q * volume (lqBody q 1 (dbl a)) +
        ENNReal.ofReal ((p - 1) ^ Fintype.card κ) * (law p m Ev * d) ≤
      2 ^ Fintype.card κ * (cst κ p q * volume (lqBody q 1 a)) := by
  have h1 : cst κ p q * volume (lqBody q 1 a) = _ := (meanVol_eq hpq (opp_id a)).symm
  have h2 : cst κ p q * volume (lqBody q 1 (dbl a)) = _ := (meanVol_eq hpq (opp_dbl a)).symm
  rw [h1, h2, ← mul_add, mul_left_comm]
  gcongr
  have hm := measurable_prod_dens (m := m) p
  have h3 : law p m Ev * d = ∫⁻ r : m → ℝ, Ev.indicator (fun r => (∏ j, dens p (r j)) * d) r := by
    rw [lintegral_indicator hE, lintegral_mul_const _ hm, law, withDensity_apply _ hE]
  rw [h3, meanVol, meanVol, ← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_add_right _ ((hm.mul_const d).indicator hE)]
  refine lintegral_mono fun r => ?_
  by_cases hr : ∀ j, 0 < r j
  · simp only []
    rw [poly_dbl hr, mul_left_comm]
    by_cases hrE : r ∈ Ev
    · rw [indicator_of_mem hrE, ← mul_add]
      gcongr
      exact h r hrE hr
    · rw [indicator_of_notMem hrE, add_zero]
      gcongr
      have := volume_poly_dbl_le hr a
      rwa [poly_dbl hr] at this
  · have h0 := prod_dens_eq_zero (p := p) hr
    by_cases hrE : r ∈ Ev
    · simp [indicator_of_mem hrE, h0]
    · simp [indicator_of_notMem hrE, h0]

/-- The mass of the directions in a set. -/
noncomputable def mass (p : ℝ) (a : m → κ → ℝ) (U : Set (κ → ℝ)) : ℝ :=
  ∑ i, ‖a i‖ ^ p * U.indicator 1 (dir (a i))

/-- A lower bound for the probability of the event which only depends on bounds for the masses. -/
theorem law_event_ge {p : ℝ} (hp : 0 < p) {R : J → ℝ} (hR : ∀ j, 0 < R j) {ε : ℝ} (hε : 0 < ε)
    {c : m → Option J} {a : m → κ → ℝ} {M μ : ℝ} (hμ0 : 0 ≤ μ) (hM : ∑ i, ‖a i‖ ^ p ≤ M)
    (hμ : ∀ j, μ ≤ ∑ i, open Classical in if c i = some j then ‖a i‖ ^ p else 0) :
    ENNReal.ofReal (Real.exp (-(M * (ε⁻¹ ^ p + ∑ j, R j ^ p))) *
      ∏ j, (1 - Real.exp (-(μ * (R j ^ p - (R j / (1 + ε)) ^ p))))) ≤
      law p m (event c (thB R ε c a) (thG R ε c a) Finset.univ) := by
  classical
  have h1e : 0 < 1 + ε := by linarith
  have hle : ∀ j, R j / (1 + ε) ≤ R j := fun j => div_le_self (hR j).le (by linarith)
  have hle' : ∀ j, (R j / (1 + ε)) ^ p < R j ^ p := fun j =>
    Real.rpow_lt_rpow (div_pos (hR j) h1e).le (div_lt_self (hR j) (by linarith)) hp
  have h0 : ∀ i, 0 ≤ thG R ε c a i := fun i => by
    unfold thG
    refine mul_nonneg (norm_nonneg _) ?_
    cases c i with
    | none => exact (inv_pos.2 hε).le
    | some j => exact (div_pos (hR j) h1e).le
  have h1 : ∀ i, thG R ε c a i ≤ thB R ε c a i := fun i => by
    unfold thG thB
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    cases c i with
    | none => exact le_rfl
    | some j => exact hle j
  rw [law_event hp c _ _ h0 h1]
  refine ENNReal.ofReal_le_ofReal ?_
  have hS : ∀ j, R j ^ p ≤ ∑ j, R j ^ p := fun j =>
    Finset.single_le_sum (f := fun j => R j ^ p) (fun j _ => Real.rpow_nonneg (hR j).le _)
      (Finset.mem_univ j)
  have hS0 : 0 ≤ ∑ j, R j ^ p := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hR j).le _
  have he0 : 0 ≤ ε⁻¹ ^ p := Real.rpow_nonneg (inv_pos.2 hε).le _
  have hG : ∑ i, thG R ε c a i ^ p ≤ M * (ε⁻¹ ^ p + ∑ j, R j ^ p) := by
    calc ∑ i, thG R ε c a i ^ p ≤ ∑ i, ‖a i‖ ^ p * (ε⁻¹ ^ p + ∑ j, R j ^ p) := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold thG
          cases c i with
          | none =>
            simp only [Option.elim]
            rw [Real.mul_rpow (norm_nonneg _) (inv_pos.2 hε).le]
            exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
          | some j =>
            simp only [Option.elim]
            rw [Real.mul_rpow (norm_nonneg _) (div_pos (hR j) h1e).le]
            exact mul_le_mul_of_nonneg_left (by linarith [hS j, (hle' j).le])
              (Real.rpow_nonneg (norm_nonneg _) _)
      _ = (∑ i, ‖a i‖ ^ p) * (ε⁻¹ ^ p + ∑ j, R j ^ p) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by gcongr
  have hB : ∀ j, μ * (R j ^ p - (R j / (1 + ε)) ^ p) ≤
      ∑ i, if c i = some j then thB R ε c a i ^ p - thG R ε c a i ^ p else 0 := by
    intro j
    have e : ∑ i, (if c i = some j then thB R ε c a i ^ p - thG R ε c a i ^ p else 0) =
        (∑ i, if c i = some j then ‖a i‖ ^ p else 0) * (R j ^ p - (R j / (1 + ε)) ^ p) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · simp only [thB, thG, hi, Option.elim]
        rw [Real.mul_rpow (norm_nonneg _) (hR j).le,
          Real.mul_rpow (norm_nonneg _) (div_pos (hR j) h1e).le]
        ring
      · rw [zero_mul]
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (sub_pos.2 (hle' j)).le
    convert hμ j
  have hpos : ∀ j, 0 ≤ 1 - Real.exp (-(μ * (R j ^ p - (R j / (1 + ε)) ^ p))) := fun j =>
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hμ0 (sub_pos.2 (hle' j)).le)))
  refine mul_le_mul (Real.exp_le_exp.2 (neg_le_neg hG)) ?_
    (Finset.prod_nonneg fun j _ => hpos j) (Real.exp_pos _).le
  refine Finset.prod_le_prod₀ (fun j _ => hpos j) fun j _ => ?_
  have := Real.exp_le_exp.2 (neg_le_neg (hB j))
  linarith

end LpZonoid

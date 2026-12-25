module

public import LpZonoid.Identity
public import LpZonoid.RogersShephardIneq

@[expose] public section

/-!
# The inequality for finitely many vectors
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal

namespace LpZonoid

variable {κ m : Type*} [Fintype κ] [Fintype m]

theorem gam_ne_zero (q : ℝ) (n : ℕ) : gam q n ≠ 0 := by
  rw [gam, Ne, lintegral_eq_zero_iff (by fun_prop)]
  intro h
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at h
  have h1 : volume (Ioi (0 : ℝ)) = 0 := by
    refine measure_mono_null (fun t ht => ?_) h
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall]
    refine ⟨ht, ?_⟩
    have ht : 0 < t := ht
    have : 0 < (t ^ q⁻¹) ^ n := pow_pos (Real.rpow_pos_of_pos ht _) _
    simp only [Pi.zero_apply, mul_eq_zero, ENNReal.ofReal_eq_zero, not_or, not_le]
    exact ⟨Real.exp_pos _, this⟩
  simp at h1

theorem gam_ne_top {q : ℝ} (hq : 0 < q) (n : ℕ) : gam q n ≠ ∞ := by
  have h0 : 0 < q⁻¹ * n + 1 := by positivity
  have h1 := Real.GammaIntegral_convergent h0
  have h2 : gam q n = ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-t) * t ^ (q⁻¹ * n + 1 - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, add_sub_cancel_right, Real.rpow_mul ht.le,
      Real.rpow_natCast]
  rw [h2]
  exact (h1.lintegral_lt_top).ne

theorem isCompact_lqBody {q : ℝ} (hq : 0 < q) (b : m → κ → ℝ) : IsCompact (lqBody q 1 b) := by
  have h1 : IsCompact {c : m → ℝ | (∀ i, 0 ≤ c i) ∧ ∑ i, c i ^ q ≤ 1} := by
    refine (isCompact_univ_pi fun i => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ ?_
    · rw [setOf_and]
      refine IsClosed.inter ?_ (isClosed_le (f := fun c : m → ℝ => ∑ i, c i ^ q)
        (g := fun _ => 1) ?_ continuous_const)
      · simp only [setOf_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      · exact continuous_finsetSum _ fun i _ =>
          (continuous_apply i).rpow_const fun _ => Or.inr hq.le
    · rintro c ⟨hc, hs⟩ i -
      refine ⟨hc i, ?_⟩
      have h2 : c i ^ q ≤ 1 := (Finset.single_le_sum (f := fun i => c i ^ q)
        (fun j _ => Real.rpow_nonneg (hc j) _) (Finset.mem_univ i)).trans hs
      by_contra h
      exact absurd h2 (not_le.2 (Real.one_lt_rpow (not_le.1 h) hq))
  have h2 := h1.image (f := fun c : m → ℝ => ∑ i, c i • b i) (by fun_prop)
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨c, a1, a2, a3⟩; exact ⟨c, ⟨a1, a2⟩, a3⟩
  · rintro ⟨c, ⟨a1, a2⟩, a3⟩; exact ⟨c, a1, a2, a3⟩

theorem simplexVol_ne_zero : simplexVol κ ≠ 0 := by
  have h : (univ : Set κ).pi (fun _ => Ioo (0 : ℝ) ((Fintype.card κ : ℝ) + 1)⁻¹) ⊆
      {c : κ → ℝ | (∀ k, 0 ≤ c k) ∧ ∑ k, c k ≤ 1} := by
    intro c hc
    refine ⟨fun k => (hc k (mem_univ k)).1.le, ?_⟩
    calc ∑ k, c k ≤ ∑ _k : κ, ((Fintype.card κ : ℝ) + 1)⁻¹ :=
          Finset.sum_le_sum fun k _ => (hc k (mem_univ k)).2.le
      _ = (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) + 1)⁻¹ := by simp
      _ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono h))
  refine (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).measure_pos _ ?_
  rw [univ_pi_nonempty_iff]
  exact fun _ => nonempty_Ioo.2 (by positivity)

theorem simplexVol_ne_top : simplexVol κ ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (measure_mono (t := (univ : Set κ).pi fun _ => Icc (0 : ℝ) 1) ?_)
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top)
  rintro c ⟨hc, hs⟩ k -
  exact ⟨hc k, (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ k)).trans hs⟩

/-- The vectors `a i` together with their negatives. -/
def dbl (a : m → κ → ℝ) : m ⊕ m → κ → ℝ := Sum.elim a fun i => -a i

/-- The index of the radius in the symmetric case. -/
def fold : m ⊕ m → m := Sum.elim id id

omit [Fintype κ] [Fintype m] in
theorem opp_id (a : m → κ → ℝ) : Opp id a := fun _ _ h h' => absurd h' h

omit [Fintype κ] [Fintype m] in
theorem opp_dbl (a : m → κ → ℝ) : Opp fold (dbl a) := by
  rintro (i | i) (j | j) h h'
  · exact absurd (congrArg Sum.inl h') h
  · simp only [fold, Sum.elim_inl, Sum.elim_inr, id] at h'; simp [dbl, h']
  · simp only [fold, Sum.elim_inl, Sum.elim_inr, id] at h'; simp [dbl, h']
  · exact absurd (congrArg Sum.inr h') h

omit [Fintype κ] in
theorem convex_poly (R : m → ℝ) (b : m → κ → ℝ) : Convex ℝ (poly R b) := by
  rintro _ ⟨c, hc, hct, rfl⟩ _ ⟨d, hd, hdt, rfl⟩ r s hr hs hrs
  refine ⟨fun i => r * c i + s * d i, fun i => ?_, ?_, ?_⟩
  · have := hc i; have := hd i; positivity
  · calc ∑ i, (r * c i + s * d i) * R i = r * ∑ i, c i * R i + s * ∑ i, d i * R i := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ r * 1 + s * 1 := by gcongr
      _ = 1 := by linarith
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

omit [Fintype κ] in
theorem zero_mem_poly (R : m → ℝ) (b : m → κ → ℝ) : (0 : κ → ℝ) ∈ poly R b :=
  ⟨0, fun _ => le_rfl, by simp, by simp⟩

omit [Fintype κ] in
theorem mem_smul_poly {R : m → ℝ} {b : m → κ → ℝ} (hR : ∀ i, 0 < R i) {c : m → ℝ}
    (hc : ∀ i, 0 ≤ c i) {θ : ℝ} (h : ∑ i, c i * R i ≤ θ) :
    ∃ y ∈ poly R b, ∑ i, c i • b i = θ • y := by
  have h0 : 0 ≤ ∑ i, c i * R i := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hR i).le
  rcases (h0.trans h).eq_or_lt with h1 | h1
  · refine ⟨0, zero_mem_poly R b, ?_⟩
    have h2 : ∑ i, c i * R i = 0 := le_antisymm (h.trans h1.symm.le) h0
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg
      fun i _ => mul_nonneg (hc i) (hR i).le).1 h2
    rw [smul_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(mul_eq_zero.1 (h3 i hi)).resolve_right (hR i).ne', zero_smul]
  · refine ⟨∑ i, (c i / θ) • b i, ⟨fun i => c i / θ, fun i => div_nonneg (hc i) h1.le, ?_, rfl⟩, ?_⟩
    · have : ∑ i, c i / θ * R i = (∑ i, c i * R i) / θ := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, div_le_one h1]; exact h
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ h1.ne']

theorem poly_dbl {r : m → ℝ} (hr : ∀ i, 0 < r i) (a : m → κ → ℝ) :
    poly (r ∘ fold) (dbl a) = symHull (poly r a) := by
  ext x
  constructor
  · rintro ⟨c, hc, hs, rfl⟩
    rw [Fintype.sum_sum_type] at hs
    have e : ∑ i, c i • dbl a i = ∑ i, c (.inl i) • a i - ∑ i, c (.inr i) • a i := by
      rw [Fintype.sum_sum_type]; simp [dbl, sub_eq_add_neg]
    have hs' : ∑ i, c (.inl i) * r i + ∑ i, c (.inr i) * r i ≤ 1 := hs
    have h1 : 0 ≤ ∑ i, c (.inl i) * r i := Finset.sum_nonneg fun i _ => mul_nonneg (hc _) (hr i).le
    have h2 : 0 ≤ ∑ i, c (.inr i) * r i := Finset.sum_nonneg fun i _ => mul_nonneg (hc _) (hr i).le
    obtain ⟨y, hy, ey⟩ := mem_smul_poly (b := a) hr (c := fun i => c (.inl i)) (fun i => hc _)
      (θ := 1 - ∑ i, c (.inr i) * r i) (by linarith)
    obtain ⟨z, hz, ez⟩ := mem_smul_poly (b := a) hr (c := fun i => c (.inr i)) (fun i => hc _) le_rfl
    exact ⟨_, ⟨h2, by linarith⟩, y, hy, z, hz, by rw [e, ey, ez]⟩
  · rintro ⟨θ, hθ, _, ⟨c, hc, hct, rfl⟩, _, ⟨d, hd, hdt, rfl⟩, rfl⟩
    have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    refine ⟨Sum.elim (fun i => (1 - θ) * c i) (fun i => θ * d i), ?_, ?_, ?_⟩
    · rintro (i | i)
      · exact mul_nonneg h1 (hc i)
      · exact mul_nonneg hθ.1 (hd i)
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, fold, id, mul_assoc,
        ← Finset.mul_sum]
      nlinarith [hθ.1, mul_le_mul_of_nonneg_left hct h1, mul_le_mul_of_nonneg_left hdt hθ.1]
    · rw [Fintype.sum_sum_type]
      simp [dbl, mul_smul, ← Finset.smul_sum, sub_eq_add_neg]

/-- The Rogers--Shephard inequality for one sample. -/
theorem volume_poly_dbl_le {r : m → ℝ} (hr : ∀ i, 0 < r i) (a : m → κ → ℝ) :
    volume (poly (r ∘ fold) (dbl a)) ≤ 2 ^ Fintype.card κ * volume (poly r a) := by
  rw [poly_dbl hr]
  have := measure_symHull_le (volume : Measure (κ → ℝ)) (isCompact_poly hr) (convex_poly r a)
    (zero_mem_poly r a)
  rwa [Module.finrank_fintype_fun_eq_card] at this

theorem integrand_le (p : ℝ) (a : m → κ → ℝ) (r : m → ℝ) :
    (∏ j, dens p (r j)) * volume (poly (r ∘ fold) (dbl a)) ≤
      2 ^ Fintype.card κ * ((∏ j, dens p (r j)) * volume (poly (r ∘ id) a)) := by
  by_cases hr : ∀ j, 0 < r j
  · rw [mul_left_comm]
    gcongr
    exact volume_poly_dbl_le hr a
  · simp [prod_dens_eq_zero hr]

/-- The constant relating the two volumes. -/
noncomputable def cst (κ : Type*) [Fintype κ] (p q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (p ^ Fintype.card κ) * simplexVol κ * gam q (Fintype.card κ)

theorem cst_ne_zero {p q : ℝ} (hpq : p.HolderConjugate q) : cst κ p q ≠ 0 := by
  have := pow_pos hpq.pos (Fintype.card κ)
  exact mul_ne_zero (mul_ne_zero (by simpa using this) simplexVol_ne_zero) (gam_ne_zero _ _)

theorem cst_ne_top {p q : ℝ} (hpq : p.HolderConjugate q) : cst κ p q ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top simplexVol_ne_top)
    (gam_ne_top hpq.symm.pos _)

/-- The volume inequality for the bodies generated by finitely many vectors. -/
theorem volume_lqBody_dbl_le {p q : ℝ} (hpq : p.HolderConjugate q) (a : m → κ → ℝ) :
    volume (lqBody q 1 (dbl a)) ≤ 2 ^ Fintype.card κ * volume (lqBody q 1 a) := by
  have h1 := meanVol_eq hpq (opp_id a)
  have h2 := meanVol_eq hpq (opp_dbl a)
  have h3 : meanVol p fold (dbl a) ≤ 2 ^ Fintype.card κ * meanVol p id a := by
    rw [meanVol, meanVol, ← lintegral_const_mul' _ _ (by finiteness)]
    exact lintegral_mono fun r => integrand_le p a r
  refine (ENNReal.mul_le_mul_iff_right (cst_ne_zero (κ := κ) hpq) (cst_ne_top hpq)).1 ?_
  calc cst κ p q * volume (lqBody q 1 (dbl a))
      = ENNReal.ofReal ((p - 1) ^ Fintype.card κ) * meanVol p fold (dbl a) := h2.symm
    _ ≤ ENNReal.ofReal ((p - 1) ^ Fintype.card κ) * (2 ^ Fintype.card κ * meanVol p id a) := by
        gcongr
    _ = 2 ^ Fintype.card κ * (ENNReal.ofReal ((p - 1) ^ Fintype.card κ) * meanVol p id a) := by ring
    _ = _ := by rw [h1, cst]; ring

theorem meanVol_ne_top {p q : ℝ} (hpq : p.HolderConjugate q) (a : m → κ → ℝ) :
    meanVol p id a ≠ ∞ := by
  intro h
  have h1 := meanVol_eq hpq (opp_id a)
  have h2 : (0 : ℝ) < (p - 1) ^ Fintype.card κ := pow_pos (by linarith [hpq.lt]) _
  rw [h, ENNReal.mul_top (by simpa using h2)] at h1
  exact (ENNReal.mul_ne_top (cst_ne_top (κ := κ) hpq)
    (isCompact_lqBody hpq.symm.pos a).measure_lt_top.ne) h1.symm

/-- If the volumes are in the extremal ratio, then so are those of almost all samples. -/
theorem ae_eq_of_eq {p q : ℝ} (hpq : p.HolderConjugate q) (a : m → κ → ℝ)
    (h : volume (lqBody q 1 (dbl a)) = 2 ^ Fintype.card κ * volume (lqBody q 1 a)) :
    ∀ᵐ r : m → ℝ, (∀ i, 0 < r i) →
      volume (symHull (poly r a)) = 2 ^ Fintype.card κ * volume (poly r a) := by
  have h1 := meanVol_eq hpq (opp_id a)
  have h2 := meanVol_eq hpq (opp_dbl a)
  have hp : (0 : ℝ) < (p - 1) ^ Fintype.card κ := pow_pos (by linarith [hpq.lt]) _
  have h3 : meanVol p fold (dbl a) = 2 ^ Fintype.card κ * meanVol p id a := by
    refine (ENNReal.mul_right_inj (by simpa using hp) ENNReal.ofReal_ne_top).1 (h2.trans ?_)
    rw [h, mul_left_comm, mul_left_comm (ENNReal.ofReal _), h1]
  have hle := integrand_le p a
  have hfin : ∫⁻ r : m → ℝ, (∏ j, dens p (r j)) * volume (poly (r ∘ fold) (dbl a)) ≠ ∞ := by
    change meanVol p fold (dbl a) ≠ ∞
    rw [h3]; exact ENNReal.mul_ne_top (by finiteness) (meanVol_ne_top hpq a)
  have hae := ae_eq_of_ae_le_of_lintegral_le (.of_forall hle) hfin
    ((aemeasurable_integrand p (opp_id a)).const_mul _) (by
      rw [lintegral_const_mul' _ _ (by finiteness)]; exact h3.ge)
  refine hae.mono fun r hr hpos => ?_
  simp only at hr
  rw [poly_dbl hpos, mul_left_comm] at hr
  refine (ENNReal.mul_right_inj ?_ ?_).1 hr
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    have h0 := hpos i
    have hp0 := hpq.pos
    rw [dens, if_pos h0, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  · refine ENNReal.prod_ne_top fun i _ => ?_
    rw [dens]; split_ifs <;> simp

end LpZonoid

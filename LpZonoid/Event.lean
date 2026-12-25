module

public import LpZonoid.Finite

@[expose] public section

/-!
# A lower bound for the probability of an event
-/

open MeasureTheory Set
open scoped ENNReal

namespace LpZonoid

variable {m J : Type*} [Fintype m]

/-- The law of the radii. -/
noncomputable def law (p : ℝ) (m : Type*) [Fintype m] : Measure (m → ℝ) :=
  volume.withDensity fun r => ∏ i, dens p (r i)

theorem measurable_prod_dens (p : ℝ) : Measurable fun r : m → ℝ => ∏ i, dens p (r i) :=
  Finset.measurable_prod _ fun i _ => (measurable_dens p).comp (measurable_pi_apply i)

theorem law_box {p : ℝ} (hp : 0 < p) {γ : m → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    law p m {r | ∀ i, γ i ≤ r i} = ENNReal.ofReal (Real.exp (-∑ i, γ i ^ p)) := by
  have hm : MeasurableSet {r : m → ℝ | ∀ i, γ i ≤ r i} := measurableSet_Ici (a := γ)
  rw [law, withDensity_apply _ hm, ← lintegral_indicator hm]
  have h1 : ∀ r : m → ℝ, {r : m → ℝ | ∀ i, γ i ≤ r i}.indicator (fun r => ∏ i, dens p (r i)) r =
      ∏ i, dens p (r i) * (if γ i ≤ r i then 1 else 0) := by
    intro r
    by_cases h : ∀ i, γ i ≤ r i
    · rw [indicator_of_mem (by exact h)]; simp [h]
    · rw [indicator_of_notMem (by exact h)]
      push Not at h
      obtain ⟨i, hi⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      rw [if_neg (not_le.2 hi), mul_zero]
  simp only [h1]
  rw [lintegral_pi_prod (fun i s => dens p s * (if γ i ≤ s then 1 else 0)) fun i =>
    (measurable_dens p).mul (Measurable.ite measurableSet_Ici measurable_const measurable_const)]
  simp only [lintegral_dens_tail hp (hγ _)]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum,
    Finset.sum_neg_distrib]

/-- All radii are at least `γ`, and in each cell of `s` some radius is less than `β`. -/
def event (c : m → Option J) (β γ : m → ℝ) (s : Finset J) : Set (m → ℝ) :=
  {r | (∀ i, γ i ≤ r i) ∧ ∀ j ∈ s, ∃ i, c i = some j ∧ r i < β i}

theorem measurableSet_event (c : m → Option J) (β γ : m → ℝ) (s : Finset J) :
    MeasurableSet (event c β γ s) := by
  have e : event c β γ s = {r | ∀ i, γ i ≤ r i} ∩
      ⋂ j ∈ s, ⋃ i ∈ {i | c i = some j}, {r | r i < β i} := by
    ext r; simp [event]
  rw [e]
  refine (measurableSet_Ici (a := γ)).inter (s.measurableSet_biInter fun j _ => ?_)
  exact (Set.toFinite _).measurableSet_biUnion fun i _ =>
    measurableSet_lt (measurable_pi_apply i) measurable_const

theorem law_event [DecidableEq J] {p : ℝ} (hp : 0 < p) (c : m → Option J) {β : m → ℝ}
    (s : Finset J) : ∀ γ : m → ℝ, (∀ i, 0 ≤ γ i) → (∀ i, γ i ≤ β i) →
    law p m (event c β γ s) = ENNReal.ofReal (Real.exp (-∑ i, γ i ^ p) *
      ∏ j ∈ s, (1 - Real.exp (-∑ i, if c i = some j then β i ^ p - γ i ^ p else 0))) := by
  induction s using Finset.induction_on with
  | empty =>
    intro γ h0 _
    rw [Finset.prod_empty, mul_one, ← law_box hp h0]
    congr 1; ext r; simp [event]
  | insert j s hj ih =>
    intro γ h0 h1
    let γ' : m → ℝ := fun i => if c i = some j then β i else γ i
    have h0' : ∀ i, 0 ≤ γ' i := fun i => by
      simp only [γ']; split_ifs
      · exact (h0 i).trans (h1 i)
      · exact h0 i
    have h1' : ∀ i, γ' i ≤ β i := fun i => by
      simp only [γ']; split_ifs
      · exact le_rfl
      · exact h1 i
    have hγ' : ∀ i, γ i ≤ γ' i := fun i => by
      simp only [γ']; split_ifs
      · exact h1 i
      · exact le_rfl
    have e : event c β γ (insert j s) = event c β γ s \ event c β γ' s := by
      ext r
      constructor
      · rintro ⟨h2, h3⟩
        refine ⟨⟨h2, fun l hl => h3 l (Finset.mem_insert_of_mem hl)⟩, fun h4 => ?_⟩
        obtain ⟨i, hi, hr⟩ := h3 j (Finset.mem_insert_self _ _)
        have := h4.1 i
        simp only [γ'] at this
        rw [if_pos hi] at this
        linarith
      · rintro ⟨⟨h2, h3⟩, h4⟩
        refine ⟨h2, fun l hl => ?_⟩
        rcases Finset.mem_insert.1 hl with rfl | hl
        · by_contra hcon
          push Not at hcon
          refine h4 ⟨fun i => ?_, h3⟩
          simp only [γ']; split_ifs with hi
          · exact hcon i hi
          · exact h2 i
        · exact h3 l hl
    have hsub : event c β γ' s ⊆ event c β γ s := fun r hr =>
      ⟨fun i => (hγ' i).trans (hr.1 i), hr.2⟩
    have hP : ∏ l ∈ s, (1 - Real.exp (-∑ i, if c i = some l then β i ^ p - γ' i ^ p else 0)) =
        ∏ l ∈ s, (1 - Real.exp (-∑ i, if c i = some l then β i ^ p - γ i ^ p else 0)) := by
      refine Finset.prod_congr rfl fun l hl => ?_
      congr 3
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · have : c i ≠ some j := fun h => hj (by rw [hi] at h; exact Option.some.inj h ▸ hl)
        simp only [γ']; rw [if_neg this]
      · rfl
    have hS : ∑ i, γ' i ^ p =
        ∑ i, γ i ^ p + ∑ i, if c i = some j then β i ^ p - γ i ^ p else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [γ']; split_ifs <;> ring
    have hQ : 0 ≤ ∏ l ∈ s,
        (1 - Real.exp (-∑ i, if c i = some l then β i ^ p - γ i ^ p else 0)) := by
      refine Finset.prod_nonneg fun l _ => sub_nonneg.2 (Real.exp_le_one_iff.2 ?_)
      rw [neg_nonpos]
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · exact sub_nonneg.2 (Real.rpow_le_rpow (h0 i) (h1 i) hp.le)
      · exact le_rfl
    rw [e, measure_diff hsub (measurableSet_event _ _ _ _).nullMeasurableSet
      (by rw [ih γ' h0' h1']; exact ENNReal.ofReal_ne_top), ih γ h0 h1, ih γ' h0' h1', hP, hS,
      ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos _).le hQ), Finset.prod_insert hj, neg_add,
      Real.exp_add]
    congr 1; ring

end LpZonoid

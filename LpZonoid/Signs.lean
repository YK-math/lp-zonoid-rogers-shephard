module

public import LpZonoid.Defs
public import LpZonoid.RogersShephardIneq

@[expose] public section

/-!
# Reflections in the coordinate hyperplanes
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal

namespace LpZonoid

variable {κ : Type*} [Fintype κ]

theorem measurePreserving_signs (ε : κ → ℤˣ) :
    MeasurePreserving (fun x : κ → ℝ => fun k => ((ε k : ℤ) : ℝ) * x k) volume volume := by
  refine volume_preserving_pi (f := fun k (s : ℝ) => ((ε k : ℤ) : ℝ) * s) fun k => ?_
  rcases Int.units_eq_one_or (ε k) with h | h
  · simp only [h, Units.val_one, Int.cast_one, one_mul]; exact MeasurePreserving.id volume
  · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    exact Measure.measurePreserving_neg volume

/-- The volume of an unconditional set is `2 ^ n` times the volume of its positive part. -/
theorem volume_abs {S : Set (κ → ℝ)} (hS : MeasurableSet S) (h0 : ∀ x ∈ S, ∀ k, 0 ≤ x k) :
    volume {x : κ → ℝ | (fun k => |x k|) ∈ S} = 2 ^ Fintype.card κ * volume S := by
  classical
  have hm : Measurable fun x : κ → ℝ => fun k => |x k| :=
    measurable_pi_iff.2 fun k => (measurable_pi_apply k).abs
  have hae : ∀ᵐ x : κ → ℝ, ∀ k, x k ≠ 0 := by
    rw [ae_all_iff]
    intro k
    have h1 : LinearMap.ker (LinearMap.proj k : (κ → ℝ) →ₗ[ℝ] ℝ) ≠ ⊤ := by
      intro h
      have : (Pi.single k 1 : κ → ℝ) ∈ LinearMap.ker (LinearMap.proj k : (κ → ℝ) →ₗ[ℝ] ℝ) := by
        rw [h]; exact Submodule.mem_top
      simp at this
    exact measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_submodule volume _ h1)
  have h2 : ∀ᵐ x : κ → ℝ, {x : κ → ℝ | (fun k => |x k|) ∈ S}.indicator (1 : (κ → ℝ) → ℝ≥0∞) x =
      ∑ ε : κ → ℤˣ, S.indicator 1 (fun k => ((ε k : ℤ) : ℝ) * x k) := by
    refine hae.mono fun x hx => ?_
    have habs : ∀ ε : κ → ℤˣ, (∀ k, 0 ≤ ((ε k : ℤ) : ℝ) * x k) →
        (fun k => ((ε k : ℤ) : ℝ) * x k) = fun k => |x k| := by
      intro ε h
      funext k
      rw [← abs_of_nonneg (h k), abs_mul]
      rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h]
    by_cases hxS : (fun k => |x k|) ∈ S
    · rw [indicator_of_mem (show x ∈ {x : κ → ℝ | (fun k => |x k|) ∈ S} from hxS)]
      let ε₀ : κ → ℤˣ := fun k => if 0 < x k then 1 else -1
      have e0 : (fun k => ((ε₀ k : ℤ) : ℝ) * x k) = fun k => |x k| := by
        refine habs ε₀ fun k => ?_
        simp only [ε₀]
        split_ifs with h
        · simpa using h.le
        · simpa using h
      rw [Finset.sum_eq_single ε₀, e0, indicator_of_mem hxS]
      · rfl
      · intro ε _ hne
        refine indicator_of_notMem (fun h => hne ?_) _
        funext k
        have h1 := h0 _ h k
        simp only [ε₀]
        split_ifs with hk
        · rcases Int.units_eq_one_or (ε k) with h | h
          · exact h
          · rw [h] at h1; simp at h1; linarith
        · rcases Int.units_eq_one_or (ε k) with h | h
          · rw [h] at h1; simp at h1
            exact absurd (lt_of_le_of_ne h1 (hx k).symm) hk
          · exact h
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [indicator_of_notMem (show x ∉ {x : κ → ℝ | (fun k => |x k|) ∈ S} from hxS)]
      refine (Finset.sum_eq_zero fun ε _ => indicator_of_notMem (fun h => hxS ?_) _).symm
      rw [← habs ε (h0 _ h)]; exact h
  have hi : Measurable (S.indicator (1 : (κ → ℝ) → ℝ≥0∞)) := measurable_one.indicator hS
  have hmS : MeasurableSet {x : κ → ℝ | (fun k => |x k|) ∈ S} := hm hS
  rw [← lintegral_indicator_one hmS, lintegral_congr_ae h2]
  have h3 : ∀ ε : κ → ℤˣ, Measurable fun x : κ → ℝ =>
      S.indicator (1 : (κ → ℝ) → ℝ≥0∞) (fun k => ((ε k : ℤ) : ℝ) * x k) :=
    fun ε => hi.comp (measurePreserving_signs ε).measurable
  have h4 : ∀ ε : κ → ℤˣ, ∫⁻ x : κ → ℝ,
      S.indicator (1 : (κ → ℝ) → ℝ≥0∞) (fun k => ((ε k : ℤ) : ℝ) * x k) = volume S :=
    fun ε => ((measurePreserving_signs ε).lintegral_comp hi).trans (lintegral_indicator_one hS)
  rw [lintegral_finsetSum _ fun ε _ => h3 ε, Finset.sum_congr rfl fun ε _ => h4 ε, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_units_int, nsmul_eq_mul]
  norm_num

/-- The standard simplex with a vertex at the origin. -/
def stdS (κ : Type*) [Fintype κ] : Set (κ → ℝ) := {c | (∀ k, 0 ≤ c k) ∧ ∑ k, c k ≤ 1}

theorem symHull_stdS : symHull (stdS κ) = {x | (fun k => |x k|) ∈ stdS κ} := by
  ext x
  constructor
  · rintro ⟨θ, hθ, a, ha, b, hb, rfl⟩
    refine ⟨fun k => abs_nonneg _, ?_⟩
    have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    calc ∑ k, |((1 - θ) • a - θ • b) k| ≤ ∑ k, ((1 - θ) * a k + θ * b k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have h2 := mul_nonneg h1 (ha.1 k)
          have h3 := mul_nonneg hθ.1 (hb.1 k)
          rw [abs_le]; constructor <;> linarith
      _ = (1 - θ) * ∑ k, a k + θ * ∑ k, b k := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (1 - θ) * 1 + θ * 1 := by
          have := ha.2; have := hb.2; have := hθ.1; gcongr
      _ = 1 := by ring
  · rintro ⟨-, h⟩
    have hs : ∀ c : κ → ℝ, (∀ k, 0 ≤ c k) → ∀ θ, ∑ k, c k ≤ θ → ∃ y ∈ stdS κ, c = θ • y := by
      intro c hc θ hθ
      have h0 : 0 ≤ ∑ k, c k := Finset.sum_nonneg fun k _ => hc k
      rcases (h0.trans hθ).eq_or_lt with h1 | h1
      · refine ⟨0, ⟨fun _ => le_rfl, by simp⟩, ?_⟩
        rw [smul_zero]; funext k
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hc i).1
          (le_antisymm (hθ.trans h1.symm.le) h0) k (Finset.mem_univ k)
      · refine ⟨θ⁻¹ • c, ⟨fun k => mul_nonneg (inv_nonneg.2 h1.le) (hc k), ?_⟩, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          rw [inv_mul_le_iff₀ h1, mul_one]; exact hθ
        · rw [smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
    have e : ∑ k, |x k| = ∑ k, max (x k) 0 + ∑ k, max (-x k) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases le_total (x k) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    simp only at h
    rw [e] at h
    have h2 : 0 ≤ ∑ k, max (x k) 0 := Finset.sum_nonneg fun k _ => le_max_right _ _
    have h3 : 0 ≤ ∑ k, max (-x k) 0 := Finset.sum_nonneg fun k _ => le_max_right _ _
    obtain ⟨y, hy, ey⟩ := hs (fun k => max (x k) 0) (fun k => le_max_right _ _)
      (1 - ∑ k, max (-x k) 0) (by linarith)
    obtain ⟨z, hz, ez⟩ := hs (fun k => max (-x k) 0) (fun k => le_max_right _ _) _ le_rfl
    refine ⟨_, ⟨h3, by linarith⟩, y, hy, z, hz, ?_⟩
    rw [← ey, ← ez]
    funext k
    simp only [Pi.sub_apply]
    rcases le_total (x k) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem measurableSet_stdS : MeasurableSet (stdS κ) := by
  rw [stdS, setOf_and]
  refine MeasurableSet.inter ?_ (measurableSet_le (by fun_prop) measurable_const)
  simp only [setOf_forall]
  exact .iInter fun k => measurableSet_le measurable_const (measurable_pi_apply k)

theorem volume_symHull_stdS :
    volume (symHull (stdS κ)) = 2 ^ Fintype.card κ * volume (stdS κ) := by
  rw [symHull_stdS]
  exact volume_abs measurableSet_stdS fun x hx => hx.1

theorem symHull_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) (K : Set E) :
    symHull (L '' K) = L '' symHull K := by
  ext x
  constructor
  · rintro ⟨θ, hθ, _, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨θ, hθ, a, ha, b, hb, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨θ, hθ, a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨θ, hθ, _, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by simp⟩

/-- Equality in the Rogers--Shephard inequality for simplices with a vertex at the origin. -/
theorem volume_symHull_simplex (w : κ → κ → ℝ) :
    volume (symHull (poly (fun _ => 1) w)) =
      2 ^ Fintype.card κ * volume (poly (fun _ => 1) w) := by
  classical
  have h1 : poly (fun _ => 1) w = Matrix.toLin' (Matrix.of w)ᵀ '' stdS κ := by
    have e : ∀ c : κ → ℝ, Matrix.toLin' (Matrix.of w)ᵀ c = ∑ k, c k • w k := by
      intro c; ext l
      simp only [Matrix.toLin'_apply, mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    ext x
    constructor
    · rintro ⟨c, hc, hs, rfl⟩; exact ⟨c, ⟨hc, by simpa using hs⟩, e c⟩
    · rintro ⟨c, ⟨hc, hs⟩, rfl⟩; exact ⟨c, hc, by simpa using hs, (e c).symm⟩
  rw [h1, symHull_image, Measure.addHaar_image_linearMap, Measure.addHaar_image_linearMap,
    volume_symHull_stdS]
  ring

end LpZonoid

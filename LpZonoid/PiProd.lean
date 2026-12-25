module

public import Mathlib

@[expose] public section

/-!
# Lebesgue integrals over products
-/

open MeasureTheory Set
open scoped ENNReal

namespace LpZonoid

theorem lintegral_pi_fin : ∀ (n : ℕ) (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) = ∏ i, ∫⁻ s, f i s := by
  intro n
  induction n with
  | zero => intro f _; simp [volume_pi, Measure.pi_of_empty]
  | succ n ih =>
    intro f hf
    have hm : Measurable fun x : Fin (n + 1) → ℝ => ∏ i, f i (x i) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    have h1 := ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm).lintegral_comp hm
    rw [← h1, Measure.volume_eq_prod]
    have h2 : ∀ x : ℝ × (Fin n → ℝ),
        ∏ i, f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm x i) =
          f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i) := by
      intro x
      simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ,
        Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.cons_zero]
      rfl
    simp_rw [h2]
    rw [lintegral_prod_mul (μ := volume) (ν := volume) (f := f 0)
      (g := fun y : Fin n → ℝ => ∏ i : Fin n, f i.succ (y i)) (hf 0).aemeasurable
      (Finset.measurable_prod _ fun i _ =>
        (hf (Fin.succ i)).comp (measurable_pi_apply i)).aemeasurable, ih (fun i => f i.succ) fun i => hf (Fin.succ i),
      Fin.prod_univ_succ]

theorem lintegral_pi_prod {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → ℝ, ∏ i, f i (x i) = ∏ i, ∫⁻ s, f i s := by
  let e := (Fintype.equivFin ι).symm
  have hm : Measurable fun x : ι → ℝ => ∏ i, f i (x i) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e).lintegral_comp hm,
    ← e.prod_comp, ← lintegral_pi_fin _ (fun i => f (e i)) fun i => hf _]
  refine lintegral_congr fun x => ?_
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MeasurableEquiv.piCongrLeft_apply_apply]

/-- The function on `J` equal to `t` along `g` and to `y` off the range of `g`. -/
noncomputable def glue {κ J : Type*} (g : κ → J) (t : κ → ℝ) (y : {j // j ∉ range g} → ℝ) :
    J → ℝ := by
  classical
  exact fun j => if h : j ∈ range g then t h.choose else y ⟨j, h⟩

theorem glue_apply {κ J : Type*} {g : κ → J} (hg : Function.Injective g) (t : κ → ℝ)
    (y : {j // j ∉ range g} → ℝ) (k : κ) : glue g t y (g k) = t k := by
  have h : g k ∈ range g := ⟨k, rfl⟩
  rw [glue, dif_pos h]
  exact congrArg t (hg h.choose_spec)

theorem glue_off {κ J : Type*} (g : κ → J) (t : κ → ℝ)
    (y : {j // j ∉ range g} → ℝ) (j : {j // j ∉ range g}) : glue g t y j = y j := by
  rw [glue, dif_neg j.2]

/-- The index set as a disjoint union. -/
noncomputable def splitEquiv {κ J : Type*} {g : κ → J} (hg : Function.Injective g) :
    κ ⊕ {j // j ∉ range g} ≃ J := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun j => j ∈ range g))

theorem splitEquiv_inl {κ J : Type*} {g : κ → J} (hg : Function.Injective g) (k : κ) :
    splitEquiv hg (.inl k) = g k := by simp [splitEquiv]

theorem splitEquiv_inr {κ J : Type*} {g : κ → J} (hg : Function.Injective g)
    (j : {j // j ∉ range g}) : splitEquiv hg (.inr j) = j := by simp [splitEquiv]


theorem prod_split {κ J M : Type*} [Fintype κ] [Fintype J] [CommMonoid M] {g : κ → J}
    [Fintype {j // j ∉ range g}] (hg : Function.Injective g) (f : J → M) :
    ∏ j, f j = (∏ k, f (g k)) * ∏ j : {j // j ∉ range g}, f j := by
  rw [← (splitEquiv hg).prod_comp, Fintype.prod_sum_type]
  simp only [splitEquiv_inl, splitEquiv_inr]

theorem sum_split {κ J M : Type*} [Fintype κ] [Fintype J] [AddCommMonoid M] {g : κ → J}
    [Fintype {j // j ∉ range g}] (hg : Function.Injective g) (f : J → M) :
    ∑ j, f j = (∑ k, f (g k)) + ∑ j : {j // j ∉ range g}, f j := by
  rw [← (splitEquiv hg).sum_comp, Fintype.sum_sum_type]
  simp only [splitEquiv_inl, splitEquiv_inr]

theorem lintegral_split {κ J : Type*} [Fintype κ] [Fintype J] {g : κ → J}
    [Fintype {j // j ∉ range g}] (hg : Function.Injective g) {F : (J → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ r, F r = ∫⁻ t : κ → ℝ, ∫⁻ y : {j // j ∉ range g} → ℝ, F (glue g t y) := by
  let e := splitEquiv hg
  have h1 := volume_measurePreserving_piCongrLeft (fun _ : J => ℝ) e
  have h2 := volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : κ ⊕ {j // j ∉ range g} => ℝ)
  have h3 := h1.comp h2
  rw [← h3.lintegral_comp hF, Measure.volume_eq_prod]
  refine (lintegral_prod _ (hF.comp h3.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun t => lintegral_congr fun y => congrArg F (funext fun j => ?_)
  obtain ⟨s, rfl⟩ := e.surjective j
  simp only [Function.comp_apply]
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rcases s with k | j
  · rw [splitEquiv_inl, glue_apply hg]; rfl
  · rw [splitEquiv_inr, glue_off]; rfl

end LpZonoid

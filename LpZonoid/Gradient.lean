module

public import LpZonoid.Defs

@[expose] public section

/-!
# The gradient map

The volume of the `ℓ_q` body is the integral of the determinant of the Hessian.
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal

namespace LpZonoid

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

theorem hasDerivAt_pos_rpow {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ p) (p * max s 0 ^ (p - 1)) s := by
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
  have h1 : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (by linarith)
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [max_eq_right h.le, h1, mul_zero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    rw [max_eq_right (le_of_lt hx), h0]
  · rw [max_self, h1, mul_zero]
    have a : HasDerivWithinAt (fun s : ℝ => max s 0 ^ p) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
        (fun x hx => by rw [max_eq_right hx, h0]) (by rw [max_self, h0])
    have b : HasDerivWithinAt (fun s : ℝ => max s 0 ^ p) 0 (Ici 0) 0 := by
      have := (Real.hasDerivAt_rpow_const (x := 0) (p := p) (Or.inr hp.le)).hasDerivWithinAt
        (s := Ici 0)
      rw [h1, mul_zero] at this
      exact this.congr (fun x hx => by rw [max_eq_left hx]) (by rw [max_self])
    have := a.union b
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [max_eq_left h.le]
    refine (Real.hasDerivAt_rpow_const (Or.inl h.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    rw [max_eq_left (le_of_lt hx)]

theorem hasDerivAt_wt {p : ℝ} (hp : 1 < p) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s : ℝ => max s 0 ^ (p - 1)) (wt p s) s := by
  have h1 : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (by linarith)
  rcases lt_or_gt_of_ne hs with h | h
  · rw [wt, if_neg h.not_gt]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    rw [max_eq_right (le_of_lt hx), h1]
  · rw [wt, if_pos h]
    have := Real.hasDerivAt_rpow_const (x := s) (p := p - 1) (Or.inl h.ne')
    rw [show p - 1 - 1 = p - 2 by ring] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    rw [max_eq_left (le_of_lt hx)]

/-- `u ↦ u ⬝ᵥ v` as a continuous linear map. -/
noncomputable def dotL (v : κ → ℝ) : (κ → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => u ⬝ᵥ v
      map_add' := fun a b => add_dotProduct a b v
      map_smul' := fun c a => smul_dotProduct c a v }

@[simp] theorem dotL_apply (v u : κ → ℝ) : dotL v u = u ⬝ᵥ v := rfl

/-- The regular points: no product with a nonzero generating vector vanishes. -/
def reg (b : ι → κ → ℝ) : Set (κ → ℝ) := {u | ∀ i, b i ≠ 0 → u ⬝ᵥ b i ≠ 0}

theorem hasFDerivAt_grad [DecidableEq κ] {p : ℝ} (hp : 1 < p) {b : ι → κ → ℝ} {u : κ → ℝ}
    (hu : u ∈ reg b) :
    HasFDerivAt (grad p b) (LinearMap.toContinuousLinearMap (Matrix.toLin' (hess p b u))) u := by
  have h : ∀ i ∈ Finset.univ, HasFDerivAt (fun u : κ → ℝ => max (u ⬝ᵥ b i) 0 ^ (p - 1) • b i)
      ((wt p (u ⬝ᵥ b i) • dotL (b i)).smulRight (b i)) u := by
    intro i _
    by_cases hb : b i = 0
    · simp only [hb, smul_zero]
      convert hasFDerivAt_const (0 : κ → ℝ) u using 1
      ext; simp
    · have := (hasDerivAt_wt hp (hu i hb)).comp_hasFDerivAt u (dotL (b i)).hasFDerivAt
      exact this.smul_const (b i)
  have h2 := HasFDerivAt.fun_sum h
  have e : grad p b = fun u : κ → ℝ => ∑ i, max (u ⬝ᵥ b i) 0 ^ (p - 1) • b i := rfl
  rw [e]
  convert h2 using 1
  ext v k
  simp [hess_mulVec]

theorem isOpen_reg (b : ι → κ → ℝ) : IsOpen (reg b) := by
  have : reg b = ⋂ i, {u | b i ≠ 0 → u ⬝ᵥ b i ≠ 0} := by ext; simp [reg]
  rw [this]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases hb : b i = 0
  · simp [hb]
  · simp only [ne_eq, hb, not_false_eq_true, forall_true_left]
    exact isOpen_ne_fun (dotL (b i)).continuous continuous_const

theorem pos_rpow_inj {r s t : ℝ} (hr : 0 < r) (h : max s 0 ^ r = max t 0 ^ r) (hs : 0 < s) :
    s = t := by
  have := (Real.rpow_left_inj (le_max_right s 0) (le_max_right t 0) hr.ne').1 h
  rw [max_eq_left hs.le] at this
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht] at this; linarith
  · rwa [max_eq_left ht] at this

theorem grad_dot (p : ℝ) (b : ι → κ → ℝ) (u v : κ → ℝ) :
    v ⬝ᵥ grad p b u = ∑ i, max (u ⬝ᵥ b i) 0 ^ (p - 1) * (v ⬝ᵥ b i) := by
  simp [grad, dotProduct_sum, dotProduct_smul]

theorem injOn_grad [DecidableEq κ] {p : ℝ} (hp : 1 < p) (b : ι → κ → ℝ) :
    InjOn (grad p b) {u | (hess p b u).det ≠ 0} := by
  intro u hu v _ huv
  have h0 : ∑ i, (max (u ⬝ᵥ b i) 0 ^ (p - 1) - max (v ⬝ᵥ b i) 0 ^ (p - 1)) *
      (u ⬝ᵥ b i - v ⬝ᵥ b i) = 0 := by
    have e1 := grad_dot p b u (u - v)
    have e2 := grad_dot p b v (u - v)
    rw [huv, e2] at e1
    simp only [sub_mul, Finset.sum_sub_distrib]
    simp only [sub_dotProduct] at e1
    linarith
  have hm : ∀ s t : ℝ, 0 ≤ (max s 0 ^ (p - 1) - max t 0 ^ (p - 1)) * (s - t) := by
    intro s t
    rcases le_total s t with h | h
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ?_) (sub_nonpos.2 h)
      exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 h) (by linarith)
    · refine mul_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 h)
      exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 h) (by linarith)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hm _ _).1 h0
  have h2 : hess p b u *ᵥ (u - v) = 0 := by
    rw [hess_mulVec]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [sub_dotProduct]
    by_cases hs : 0 < u ⬝ᵥ b i
    · rcases mul_eq_zero.1 (h1 i hi) with h | h
      · rw [← pos_rpow_inj (by linarith) (sub_eq_zero.1 h) hs]; simp
      · rw [h]; simp
    · simp [wt, hs]
  have h3 := Matrix.eq_zero_of_mulVec_eq_zero hu h2
  exact sub_eq_zero.1 h3

/-- The image of the singular points is a null set. -/
theorem volume_image_sing {p : ℝ} (hp : 1 < p) (b : ι → κ → ℝ) :
    volume (grad p b '' (reg b)ᶜ) = 0 := by
  classical
  let S : Finset ι → Set (κ → ℝ) := fun Z =>
    {u | ∀ i, b i ≠ 0 → (u ⬝ᵥ b i = 0 ↔ i ∈ Z)}
  have hcov : (reg b)ᶜ ⊆ ⋃ Z ∈ {Z : Finset ι | ∃ i ∈ Z, b i ≠ 0}, S Z := by
    intro u hu
    simp only [reg, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hu
    obtain ⟨i, hi, hui⟩ := hu
    simp only [mem_iUnion]
    exact ⟨Finset.univ.filter fun i => u ⬝ᵥ b i = 0, ⟨i, by simpa using hui, hi⟩,
      fun j _ => by simp⟩
  refine measure_mono_null (image_mono hcov) ?_
  rw [image_iUnion₂]
  refine (measure_biUnion_null_iff (Set.toFinite _).countable).2 ?_
  rintro Z ⟨i, hiZ, hi⟩
  let b' : ι → κ → ℝ := fun j => if j ∈ Z then 0 else b j
  have hsub : S Z ⊆ reg b' := by
    intro u hu j hj
    by_cases hjZ : j ∈ Z
    · simp [b', hjZ] at hj
    · simp only [b', hjZ, if_false] at hj ⊢
      exact fun h => hjZ ((hu j hj).1 h)
  have himg : grad p b '' S Z = grad p b' '' S Z := by
    refine image_congr fun u hu => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjZ : j ∈ Z
    · by_cases hj : b j = 0
      · simp [b', hj]
      · rw [(hu j hj).2 hjZ]
        simp [b', hjZ, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · simp [b', hjZ]
  rw [himg]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun u hu => (hasFDerivAt_grad hp (hsub hu)).differentiableAt.differentiableWithinAt) ?_
  have hker : S Z ⊆ (LinearMap.ker (dotL (b i)).toLinearMap : Set (κ → ℝ)) := by
    intro u hu
    simpa using (hu i hi).2 hiZ
  refine measure_mono_null hker (Measure.addHaar_submodule volume _ fun h => hi ?_)
  have : b i ∈ LinearMap.ker (dotL (b i)).toLinearMap := by rw [h]; trivial
  exact dotProduct_self_eq_zero.1 (by simpa using this)

end LpZonoid

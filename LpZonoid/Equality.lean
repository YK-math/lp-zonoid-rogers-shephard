module

public import LpZonoid.Finite
public import LpZonoid.Signs

@[expose] public section

/-!
# The equality cases for finitely many vectors
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal

namespace LpZonoid

variable {κ m : Type*} [Fintype κ] [Fintype m] [DecidableEq κ]

/-- The nonzero vectors are positive multiples of the members of a basis `a ∘ f`. -/
def Simplicial (a : m → κ → ℝ) : Prop :=
  ∃ f : κ → m, (rowM a f).det ≠ 0 ∧ ∀ i, a i = 0 ∨ ∃ k, ∃ t : ℝ, 0 ≤ t ∧ a i = t • a (f k)

omit [Fintype m] in
theorem exists_coord {a : m → κ → ℝ} {f : κ → m} (hf : (rowM a f).det ≠ 0) (x : κ → ℝ) :
    ∃ β : κ → ℝ, x = ∑ k, β k • a (f k) := by
  refine ⟨x ᵥ* (rowM a f)⁻¹, ?_⟩
  have : (x ᵥ* (rowM a f)⁻¹) ᵥ* rowM a f = x := by
    rw [vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hf), vecMul_one]
  conv_lhs => rw [← this]
  ext l; simp [vecMul, dotProduct, rowM]

omit [Fintype m] in
theorem coord_unique {a : m → κ → ℝ} {f : κ → m} (hf : (rowM a f).det ≠ 0) {β γ : κ → ℝ}
    (h : ∑ k, β k • a (f k) = ∑ k, γ k • a (f k)) (k : κ) : β k = γ k := by
  have hli : LinearIndependent ℝ (fun k => a (f k)) :=
    Matrix.linearIndependent_rows_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hf))
  refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli (fun k => β k - γ k) ?_ k)
  simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]

omit [Fintype m] in
theorem exists_neg_coord {a : m → κ → ℝ} (h1 : ∃ f, (rowM a f).det ≠ 0) (h2 : ¬ Simplicial a) :
    ∃ f, (rowM a f).det ≠ 0 ∧ ∃ j, ∃ β : κ → ℝ, a j = ∑ k, β k • a (f k) ∧ ∃ k, β k < 0 := by
  by_contra hcon
  have H : ∀ f, (rowM a f).det ≠ 0 → ∀ j, ∀ β : κ → ℝ, a j = ∑ k, β k • a (f k) →
      ∀ k, 0 ≤ β k := by
    intro f hf j β hβ k
    by_contra hk
    exact hcon ⟨f, hf, j, β, hβ, k, not_le.1 hk⟩
  obtain ⟨f, hf⟩ := h1
  refine h2 ⟨f, hf, fun i => ?_⟩
  by_contra hi
  push Not at hi
  obtain ⟨hi0, hi⟩ := hi
  obtain ⟨β, hβ⟩ := exists_coord hf (a i)
  have hβ0 := H f hf i β hβ
  obtain ⟨k₁, hk₁⟩ : ∃ k, β k ≠ 0 := by
    by_contra h
    push Not at h
    exact hi0 (by rw [hβ]; simp [h])
  obtain ⟨k₂, hk₂, hne⟩ : ∃ k, β k ≠ 0 ∧ k ≠ k₁ := by
    by_contra h
    push Not at h
    refine hi k₁ (β k₁) (hβ0 k₁) ?_
    rw [hβ]
    refine Finset.sum_eq_single k₁ (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ _) h)
    by_cases h0 : β k = 0
    · rw [h0, zero_smul]
    · exact absurd (h k h0) hk
  have hf' : (rowM a (Function.update f k₁ i)).det ≠ 0 := by
    have e : rowM a (Function.update f k₁ i) =
        (rowM a f).updateRow k₁ (∑ k, β k • (rowM a f) k) := by
      ext k l
      by_cases hk : k = k₁
      · subst hk
        rw [Matrix.updateRow_self]
        change a (Function.update f k i k) l = (∑ k, β k • a (f k)) l
        rw [Function.update_self, ← hβ]
      · rw [Matrix.updateRow_ne hk]
        change a (Function.update f k₁ i k) l = a (f k) l
        rw [Function.update_of_ne hk]
    rw [e, Matrix.det_updateRow_sum]
    exact mul_ne_zero hk₁ hf
  have h3 : a (f k₁) = ∑ k, (if k = k₁ then (β k₁)⁻¹ else -(β k / β k₁)) •
      a (Function.update f k₁ i k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁), if_pos rfl, Function.update_self, hβ,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k₁), smul_add, smul_smul, inv_mul_cancel₀ hk₁,
      one_smul, add_assoc, Finset.smul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero, add_zero]
    intro k hk
    have hk' := Finset.ne_of_mem_erase hk
    rw [if_neg hk', Function.update_of_ne hk', smul_smul, ← add_smul]
    rw [show (β k₁)⁻¹ * β k + -(β k / β k₁) = 0 by ring, zero_smul]
  have h4 := H _ hf' (f k₁) _ h3 k₂
  rw [if_neg hne] at h4
  have h5 : 0 < β k₂ / β k₁ := div_pos (lt_of_le_of_ne (hβ0 _) hk₂.symm)
    (lt_of_le_of_ne (hβ0 _) hk₁.symm)
  linarith

omit [Fintype κ] [DecidableEq κ] in
theorem vertex_mem {R : m → ℝ} (hR : ∀ i, 0 < R i) (b : m → κ → ℝ) (i : m) :
    (R i)⁻¹ • b i ∈ poly R b := by
  classical
  refine ⟨Pi.single i (R i)⁻¹, fun j => ?_, ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simpa using (hR _).le
    · simp [h]
  · simp [Pi.single_apply, (hR i).ne']
  · simp [Pi.single_apply]

omit [Fintype κ] [DecidableEq κ] in
theorem poly_subset {R : m → ℝ} (hR : ∀ i, 0 < R i) {b : m → κ → ℝ} {K : Set (κ → ℝ)}
    (hK : Convex ℝ K) (h0 : (0 : κ → ℝ) ∈ K) (h : ∀ i, (R i)⁻¹ • b i ∈ K) : poly R b ⊆ K := by
  rintro _ ⟨c, hc, hs, rfl⟩
  have h1 := hK.sum_mem (t := Finset.univ) (w := fun o : Option m =>
      o.elim (1 - ∑ i, c i * R i) fun i => c i * R i)
    (z := fun o => o.elim 0 fun i => (R i)⁻¹ • b i)
    (by
      rintro (_ | i) _
      · simpa using hs
      · exact mul_nonneg (hc i) (hR i).le)
    (by rw [Fintype.sum_option]; simp)
    (by
      rintro (_ | i) _
      · exact h0
      · exact h i)
  rw [Fintype.sum_option] at h1
  simp only [Option.elim, smul_zero, zero_add] at h1
  convert h1 using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hR i).ne', mul_one]

omit [Fintype κ] [DecidableEq κ] in
theorem subset_symHull [Fintype κ] (K : Set (κ → ℝ)) : K ⊆ symHull K := fun x hx =>
  ⟨0, ⟨le_rfl, zero_le_one⟩, x, hx, x, hx, by simp⟩

omit [Fintype κ] [DecidableEq κ] in
theorem symHull_subset [Fintype κ] {K T : Set (κ → ℝ)} (hT : Convex ℝ (symHull T))
    (h : K ⊆ symHull T) : symHull K ⊆ symHull T := by
  rintro _ ⟨θ, hθ, a, ha, b, hb, rfl⟩
  have hn : -b ∈ symHull T := by
    obtain ⟨η, hη, c, hc, d, hd, e⟩ := h hb
    exact ⟨1 - η, ⟨by linarith [hη.2], by linarith [hη.1]⟩, d, hd, c, hc, by rw [e]; module⟩
  have := hT (h ha) hn (by linarith [hθ.2] : 0 ≤ 1 - θ) hθ.1 (by ring)
  rwa [smul_neg, ← sub_eq_add_neg] at this

omit [DecidableEq κ] in
/-- A convex set has larger volume than a closed subset which misses one of its points. -/
theorem volume_lt {P T : Set (κ → ℝ)} (hP : Convex ℝ P) (hT : IsCompact T) (hTP : T ⊆ P)
    (h0 : volume T ≠ 0) {y : κ → ℝ} (hy : y ∈ P) (hyT : y ∉ T) : volume T < volume P := by
  have hint : (interior P).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 := Convex.addHaar_frontier (volume : Measure (κ → ℝ)) hP
    have h2 : P ⊆ frontier P := by rw [frontier, h, diff_empty]; exact subset_closure
    exact h0 (measure_mono_null (hTP.trans h2) h1)
  have h3 : y ∈ closure (interior P) :=
    hP.closure_interior_eq_closure_of_nonempty_interior hint ▸ subset_closure hy
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h3 Tᶜ hT.isClosed.isOpen_compl hyT
  have ho : IsOpen (Tᶜ ∩ interior P) := hT.isClosed.isOpen_compl.inter isOpen_interior
  have h4 := ho.measure_pos (volume : Measure (κ → ℝ)) ⟨z, hz1, hz2⟩
  calc volume T < volume T + volume (Tᶜ ∩ interior P) :=
        ENNReal.lt_add_right hT.measure_lt_top.ne h4.ne'
    _ = volume (T ∪ (Tᶜ ∩ interior P)) :=
        (measure_union (disjoint_left.2 fun x (h1 : x ∈ T) (h2 : x ∈ Tᶜ ∩ interior P) => h2.1 h1) ho.measurableSet).symm
    _ ≤ volume P := measure_mono (union_subset hTP (inter_subset_right.trans interior_subset))

/-- An open set of samples with strict inequality. -/
theorem exists_strict {a : m → κ → ℝ} {f : κ → m} (hf : (rowM a f).det ≠ 0) {j : m} {β : κ → ℝ}
    (hj : a j = ∑ k, β k • a (f k)) {k₀ : κ} (hk₀ : β k₀ < 0) :
    ∃ O : Set (m → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ r ∈ O, (∀ i, 0 < r i) ∧
      volume (symHull (poly r a)) < 2 ^ Fintype.card κ * volume (poly r a) := by
  classical
  choose B hB using fun i => exists_coord hf (a i)
  let M : ℝ := 1 + ∑ i, ∑ k, 2 * |B i k|
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i, ∑ k, 2 * |B i k| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by positivity
    simpa [M] using this
  have hMi : ∀ i, ∑ k, 2 * |B i k| ≤ M := fun i => by
    have := Finset.single_le_sum (f := fun i => ∑ k, 2 * |B i k|)
      (fun i _ => Finset.sum_nonneg fun k _ => by positivity) (Finset.mem_univ i)
    show ∑ k, 2 * |B i k| ≤ 1 + ∑ i, ∑ k, 2 * |B i k|
    exact this.trans (by linarith)
  refine ⟨univ.pi fun i => if i ∈ range f then Ioo 1 2 else Ioo M (M + 1),
    isOpen_set_pi finite_univ fun i _ => by split_ifs <;> exact isOpen_Ioo,
    univ_pi_nonempty_iff.2 fun i => by
      split_ifs
      · exact nonempty_Ioo.2 (by norm_num)
      · exact nonempty_Ioo.2 (by linarith), fun r hr => ?_⟩
  have hr1 : ∀ k, r (f k) ∈ Ioo (1 : ℝ) 2 := fun k => by
    have : r (f k) ∈ (if f k ∈ range f then Ioo (1:ℝ) 2 else Ioo M (M + 1)) := hr (f k) (mem_univ _)
    rwa [if_pos ⟨k, rfl⟩] at this
  have hr2 : ∀ i, i ∉ range f → M < r i := fun i hi => by
    have : r i ∈ (if i ∈ range f then Ioo (1:ℝ) 2 else Ioo M (M + 1)) := hr i (mem_univ _)
    rw [if_neg hi] at this; exact this.1
  have hr0 : ∀ i, 0 < r i := fun i => by
    by_cases hi : i ∈ range f
    · obtain ⟨k, rfl⟩ := hi; linarith [(hr1 k).1]
    · linarith [hr2 i hi]
  refine ⟨hr0, ?_⟩
  have hrf : ∀ k, 0 < (r ∘ f) k := fun k => hr0 (f k)
  set T := poly (r ∘ f) (a ∘ f) with hT
  have hTc : IsCompact T := isCompact_poly hrf
  have hTP : T ⊆ poly r a := poly_subset hrf (convex_poly r a) (zero_mem_poly r a)
    fun k => vertex_mem hr0 a (f k)
  have hSc : Convex ℝ (symHull T) := by
    rw [hT, ← poly_dbl hrf]; exact convex_poly _ _
  have hPS : poly r a ⊆ symHull T := by
    refine poly_subset hr0 hSc (subset_symHull T (zero_mem_poly _ _)) fun i => ?_
    by_cases hi : i ∈ range f
    · obtain ⟨k, rfl⟩ := hi
      exact subset_symHull T (vertex_mem hrf (a ∘ f) k)
    · have hri := hr2 i hi
      have hri0 := hr0 i
      rw [hT, ← poly_dbl hrf]
      refine ⟨Sum.elim (fun k => (r i)⁻¹ * max (B i k) 0) (fun k => (r i)⁻¹ * max (-B i k) 0),
        ?_, ?_, ?_⟩
      · rintro (k | k)
        · exact mul_nonneg (inv_pos.2 hri0).le (le_max_right _ _)
        · exact mul_nonneg (inv_pos.2 hri0).le (le_max_right _ _)
      · rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, fold, id]
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ k, (r i)⁻¹ * max (B i k) 0 * r (f k) + (r i)⁻¹ * max (-B i k) 0 * r (f k) ≤
            (r i)⁻¹ * (2 * |B i k|) := by
          intro k
          have h2 : max (B i k) 0 + max (-B i k) 0 = |B i k| := by
            rcases le_total (B i k) 0 with h | h
            · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
            · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
          calc _ = (r i)⁻¹ * (r (f k) * (max (B i k) 0 + max (-B i k) 0)) := by ring
            _ ≤ _ := by
              rw [h2]
              have := (hr1 k).2.le
              gcongr
        refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
        rw [← Finset.mul_sum, inv_mul_le_iff₀ hri0, mul_one]
        exact (hMi i).trans hri.le
      · rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, dbl, Function.comp_apply]
        rw [← Finset.sum_add_distrib]
        conv_rhs => rw [hB i, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_smul]
        congr 1
        rcases le_total (B i k) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hT0 : volume T ≠ 0 := by
    rw [hT, volume_simplex (a ∘ f) hrf]
    refine mul_ne_zero ?_ simplexVol_ne_zero
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos (abs_pos.2 hf) (Finset.prod_pos fun k _ => inv_pos.2 (hrf k))
  have hy : (r j)⁻¹ • a j ∉ T := by
    rintro ⟨c, hc, -, hcx⟩
    rw [hj, Finset.smul_sum] at hcx
    simp only [smul_smul] at hcx
    have h1 := coord_unique hf hcx k₀
    have h2 := mul_neg_of_pos_of_neg (inv_pos.2 (hr0 j)) hk₀
    linarith [hc k₀]
  have hlt := volume_lt (convex_poly r a) hTc hTP hT0 (vertex_mem hr0 a j) hy
  calc volume (symHull (poly r a)) ≤ volume (symHull T) :=
        measure_mono (symHull_subset hSc hPS)
    _ ≤ 2 ^ Fintype.card κ * volume T := by
        rw [hT, ← poly_dbl hrf]; exact volume_poly_dbl_le hrf _
    _ < _ := (ENNReal.mul_lt_mul_iff_right (by simp) (by finiteness)).2 hlt

theorem exists_det_ne_zero {p q : ℝ} (hpq : p.HolderConjugate q) {a : m → κ → ℝ}
    (h : volume (lqBody q 1 a) ≠ 0) : ∃ f, (rowM a f).det ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ∀ u, (hess p a u).det = 0 := fun u => by
    have h2 := det_sum_vecMulVec (fun i => wt p (u ⬝ᵥ a i)) a
    have h4 : ∑ f : κ → m, (Matrix.of fun k => a (f k)).det ^ 2 * ∏ k, wt p (u ⬝ᵥ a (f k)) = 0 :=
      Finset.sum_eq_zero fun f _ => by
        rw [show (Matrix.of fun k => a (f k)).det = 0 from hcon f]; ring
    rw [h4] at h2
    have h5 : ((Fintype.card κ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    exact (mul_eq_zero.1 h2).resolve_left h5
  have h3 := gam_mul_volume hpq a
  simp only [h1, ENNReal.ofReal_zero, mul_zero, lintegral_zero, mul_eq_zero] at h3
  exact h3.elim (gam_ne_zero _ _) h

theorem simplicial_of_eq {p q : ℝ} (hpq : p.HolderConjugate q) {a : m → κ → ℝ}
    (h0 : volume (lqBody q 1 a) ≠ 0)
    (h : volume (lqBody q 1 (dbl a)) = 2 ^ Fintype.card κ * volume (lqBody q 1 a)) :
    Simplicial a := by
  by_contra hs
  obtain ⟨f, hf, j, β, hj, k₀, hk₀⟩ := exists_neg_coord (exists_det_ne_zero hpq h0) hs
  obtain ⟨O, hO, hOn, hOs⟩ := exists_strict hf hj hk₀
  have hae := ae_eq_of_eq hpq a h
  have h1 : volume O = 0 := by
    refine measure_mono_null (fun r hr => ?_) hae
    simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp]
    exact ⟨(hOs r hr).1, (hOs r hr).2.ne⟩
  exact (hO.measure_pos volume hOn).ne' h1

/-- For simplicial families every sample is a simplex. -/
theorem volume_symHull_eq_of_simplicial {a : m → κ → ℝ} (hs : Simplicial a) {r : m → ℝ}
    (hr : ∀ i, 0 < r i) :
    volume (symHull (poly r a)) = 2 ^ Fintype.card κ * volume (poly r a) := by
  classical
  obtain ⟨f, hf, hi⟩ := hs
  have hne : ∀ k, a (f k) ≠ 0 := fun k h =>
    hf (Matrix.det_eq_zero_of_row_eq_zero k fun l => congrFun h l)
  have key : ∀ k, ∃ s : ℝ, 0 < s ∧ s • a (f k) ∈ poly r a ∧
      ∀ i, ∀ t : ℝ, 0 ≤ t → a i = t • a (f k) → t / r i ≤ s := by
    intro k
    let τ : m → ℝ := fun i => if h : ∃ t : ℝ, 0 ≤ t ∧ a i = t • a (f k) then h.choose / r i else 0
    have hτ : ∀ i, ∀ t : ℝ, 0 ≤ t → a i = t • a (f k) → τ i = t / r i := by
      intro i t ht hit
      have h : ∃ t : ℝ, 0 ≤ t ∧ a i = t • a (f k) := ⟨t, ht, hit⟩
      simp only [τ]
      rw [dif_pos h]
      congr 1
      exact smul_left_injective ℝ (hne k) (h.choose_spec.2.symm.trans hit)
    obtain ⟨i₀, -, hmax⟩ := Finset.univ.exists_max_image τ ⟨f k, Finset.mem_univ _⟩
    have hpos : 0 < τ i₀ := by
      refine lt_of_lt_of_le ?_ (hmax (f k) (Finset.mem_univ _))
      rw [hτ (f k) 1 zero_le_one (one_smul _ _).symm]
      exact div_pos one_pos (hr _)
    refine ⟨τ i₀, hpos, ?_, fun i t ht hit => ?_⟩
    · have h : ∃ t : ℝ, 0 ≤ t ∧ a i₀ = t • a (f k) := by
        by_contra h
        simp only [τ] at hpos
        rw [dif_neg h] at hpos
        exact lt_irrefl _ hpos
      obtain ⟨t, ht, hit⟩ := h
      rw [hτ i₀ t ht hit]
      have := vertex_mem hr a i₀
      rw [hit, smul_smul] at this
      rwa [div_eq_inv_mul]
    · rw [← hτ i t ht hit]; exact hmax i (Finset.mem_univ _)
  choose s hs0 hsm hsmax using key
  have hone : ∀ _k : κ, (0 : ℝ) < 1 := fun _ => one_pos
  have e : poly r a = poly (fun _ => 1) fun k => s k • a (f k) := by
    refine Subset.antisymm (poly_subset hr (convex_poly _ _) (zero_mem_poly _ _) fun i => ?_)
      (poly_subset hone (convex_poly _ _) (zero_mem_poly _ _) fun k => ?_)
    · rcases hi i with h | ⟨k, t, ht, hit⟩
      · rw [h, smul_zero]; exact zero_mem_poly _ _
      · have h1 := vertex_mem hone (fun k => s k • a (f k)) k
        rw [inv_one, one_smul] at h1
        have h2 := hsmax k i t ht hit
        have h3 : 0 ≤ t / r i := div_nonneg ht (hr i).le
        have h4 := (convex_poly (fun _ => 1) fun k => s k • a (f k)).smul_mem_of_zero_mem
          (zero_mem_poly _ _) h1 (t := t / r i / s k)
          ⟨div_nonneg h3 (hs0 k).le, (div_le_one (hs0 k)).2 h2⟩
        rw [smul_smul, div_mul_cancel₀ _ (hs0 k).ne'] at h4
        rwa [hit, smul_smul, ← div_eq_inv_mul]
    · rw [inv_one, one_smul]; exact hsm k
  rw [e]
  exact volume_symHull_simplex _

theorem eq_of_simplicial {p q : ℝ} (hpq : p.HolderConjugate q) {a : m → κ → ℝ}
    (hs : Simplicial a) :
    volume (lqBody q 1 (dbl a)) = 2 ^ Fintype.card κ * volume (lqBody q 1 a) := by
  have h1 := meanVol_eq hpq (opp_id a)
  have h2 := meanVol_eq hpq (opp_dbl a)
  have h3 : meanVol p fold (dbl a) = 2 ^ Fintype.card κ * meanVol p id a := by
    rw [meanVol, meanVol, ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_congr fun r => ?_
    by_cases hr : ∀ j, 0 < r j
    · rw [poly_dbl hr, volume_symHull_eq_of_simplicial hs hr, mul_left_comm]; rfl
    · simp [prod_dens_eq_zero hr]
  refine (ENNReal.mul_right_inj (cst_ne_zero (κ := κ) hpq) (cst_ne_top hpq)).1 ?_
  calc cst κ p q * volume (lqBody q 1 (dbl a))
      = ENNReal.ofReal ((p - 1) ^ Fintype.card κ) * meanVol p fold (dbl a) := h2.symm
    _ = 2 ^ Fintype.card κ * (ENNReal.ofReal ((p - 1) ^ Fintype.card κ) * meanVol p id a) := by
        rw [h3]; ring
    _ = _ := by rw [h1, cst]; ring

/-- The equality cases for finitely many vectors. -/
theorem volume_eq_iff {p q : ℝ} (hpq : p.HolderConjugate q) (a : m → κ → ℝ) :
    volume (lqBody q 1 (dbl a)) = 2 ^ Fintype.card κ * volume (lqBody q 1 a) ↔
      volume (lqBody q 1 a) = 0 ∨ Simplicial a := by
  constructor
  · intro h
    by_cases h0 : volume (lqBody q 1 a) = 0
    · exact Or.inl h0
    · exact Or.inr (simplicial_of_eq hpq h0 h)
  · rintro (h | h)
    · have := volume_lqBody_dbl_le hpq a
      rw [h, mul_zero] at this
      rw [h, mul_zero]; exact le_antisymm this zero_le
    · exact eq_of_simplicial hpq h

end LpZonoid

module

public import LpZonoid.Defs

@[expose] public section

/-!
# Decomposition of the random polytope into simplices
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal

namespace LpZonoid

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Reduction to linearly independent supports. -/
theorem exists_indep_support {b : ι → κ → ℝ} {R : ι → ℝ} (hR : ∀ i, 0 < R i) :
    ∀ (N : ℕ) (c : ι → ℝ), (∀ i, 0 ≤ c i) → (Finset.univ.filter fun i => c i ≠ 0).card ≤ N →
      ∃ c' : ι → ℝ, (∀ i, 0 ≤ c' i) ∧ ∑ i, c' i • b i = ∑ i, c i • b i ∧
        ∑ i, c' i * R i ≤ ∑ i, c i * R i ∧ LinearIndepOn ℝ b {i | c' i ≠ 0} := by
  classical
  intro N
  induction N with
  | zero =>
    intro c hc h0
    refine ⟨c, hc, rfl, le_rfl, ?_⟩
    have : {i | c i ≠ 0} = ∅ := by
      ext i
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      by_contra h
      have : i ∈ Finset.univ.filter fun i => c i ≠ 0 := by simpa using h
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 h0)] at this
      simp at this
    rw [this]; exact linearIndepOn_empty ℝ b
  | succ N ih =>
    intro c hc hN
    by_cases hli : LinearIndepOn ℝ b {i | c i ≠ 0}
    · exact ⟨c, hc, rfl, le_rfl, hli⟩
    -- a dependence with nonpositive cost
    have hdep : ∃ d : ι → ℝ, (∀ i, c i = 0 → d i = 0) ∧ ∑ i, d i • b i = 0 ∧
        ∑ i, d i * R i ≤ 0 ∧ d ≠ 0 := by
      have : ∃ d : ι → ℝ, (∀ i, c i = 0 → d i = 0) ∧ ∑ i, d i • b i = 0 ∧ d ≠ 0 := by
        rw [LinearIndepOn, Fintype.not_linearIndependent_iff] at hli
        obtain ⟨g, hg, ⟨j, hj⟩, hgj⟩ := hli
        refine ⟨fun i => if h : c i ≠ 0 then g ⟨i, h⟩ else 0, fun i hi => by simp [hi], ?_, ?_⟩
        · rw [← hg, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i => c i ≠ 0))
            (fun i _ hi => by
              have : ¬ (c i ≠ 0) := by simpa using hi
              simp only []; rw [dif_neg this, zero_smul]),
            Finset.sum_subtype (Finset.univ.filter fun i => c i ≠ 0)
              (p := fun i => i ∈ {i | c i ≠ 0}) (by intro i; simp)]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact congrArg (· • b (i : ι)) (dif_pos (show c i ≠ 0 from i.2))
        · intro h
          have := congrFun h j
          simp only [Pi.zero_apply] at this
          rw [dif_pos (show c j ≠ 0 from hj)] at this
          exact hgj this
      obtain ⟨d, h1, h2, h3⟩ := this
      rcases le_total (∑ i, d i * R i) 0 with h | h
      · exact ⟨d, h1, h2, h, h3⟩
      · refine ⟨-d, fun i hi => by simp [h1 i hi], ?_, ?_, neg_ne_zero.2 h3⟩
        · simp [Finset.sum_neg_distrib, h2]
        · simpa [Finset.sum_neg_distrib] using h
    obtain ⟨d, hd0, hdb, hdR, hdne⟩ := hdep
    have hneg : ∃ i, d i < 0 := by
      by_contra h
      push Not at h
      have h0 : ∑ i, d i * R i = 0 :=
        le_antisymm hdR (Finset.sum_nonneg fun i _ => mul_nonneg (h i) (hR i).le)
      refine hdne (funext fun i => ?_)
      have := (Finset.sum_eq_zero_iff_of_nonneg
        fun i _ => mul_nonneg (h i) (hR i).le).1 h0 i (Finset.mem_univ i)
      exact (mul_eq_zero.1 this).resolve_right (hR i).ne'
    obtain ⟨j, hj, hjmin⟩ := (Finset.univ.filter fun i => d i < 0).exists_min_image
      (fun i => c i / (-d i)) (by obtain ⟨i, hi⟩ := hneg; exact ⟨i, by simpa using hi⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hjmin
    set s := c j / (-d j) with hs
    have hs0 : 0 ≤ s := div_nonneg (hc j) (by linarith)
    have hnn : ∀ i, 0 ≤ c i + s * d i := by
      intro i
      rcases lt_or_ge (d i) 0 with h | h
      · have := hjmin i h
        rw [le_div_iff₀ (by linarith)] at this
        linarith
      · have := hc i; positivity
    have hzj : c j + s * d j = 0 := by
      have : d j ≠ 0 := hj.ne
      rw [hs, div_neg, neg_mul, div_mul_cancel₀ _ this, add_neg_cancel]
    have hcj : c j ≠ 0 := fun h => by have := hd0 j h; linarith
    obtain ⟨c', a1, a2, a3, a4⟩ := ih (fun i => c i + s * d i) hnn (by
      have : (Finset.univ.filter fun i => c i + s * d i ≠ 0) ⊂
          Finset.univ.filter fun i => c i ≠ 0 := by
        refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨j, by simpa using hcj, by simpa using hzj⟩
        intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h h'; exact h (by rw [h', hd0 i h']; ring)
      have := Finset.card_lt_card this
      omega)
    refine ⟨c', a1, ?_, ?_, a4⟩
    · rw [a2]
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hdb, smul_zero,
        add_zero]
    · refine a3.trans ?_
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have := mul_nonpos_of_nonneg_of_nonpos hs0 hdR
      linarith

variable [DecidableEq κ]

/-- The matrix with rows `b (f k)`. -/
def rowM (b : ι → κ → ℝ) (f : κ → ι) : Matrix κ κ ℝ := Matrix.of fun k => b (f k)

/-- The solution `u` of `u ⬝ᵥ b (f k) = R (f k)`. -/
noncomputable def dual (b : ι → κ → ℝ) (R : ι → ℝ) (f : κ → ι) : κ → ℝ :=
  (rowM b f)⁻¹ *ᵥ (R ∘ f)

/-- `f` lists the vertices of a facet not containing the origin. -/
def Facet (b : ι → κ → ℝ) (R : ι → ℝ) (f : κ → ι) : Prop :=
  (rowM b f).det ≠ 0 ∧ ∀ i, dual b R f ⬝ᵥ b i ≤ R i

theorem dual_dot {b : ι → κ → ℝ} {R : ι → ℝ} {f : κ → ι} (hf : (rowM b f).det ≠ 0) (k : κ) :
    dual b R f ⬝ᵥ b (f k) = R (f k) := by
  have : rowM b f *ᵥ dual b R f = R ∘ f := by
    rw [dual, mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hf), one_mulVec]
  rw [dotProduct_comm]
  exact congrFun this k

theorem dual_unique {b : ι → κ → ℝ} {R : ι → ℝ} {f : κ → ι} (hf : (rowM b f).det ≠ 0)
    {u : κ → ℝ} (hu : ∀ k, u ⬝ᵥ b (f k) = R (f k)) : u = dual b R f := by
  have : rowM b f *ᵥ u = R ∘ f := by
    ext k
    exact (dotProduct_comm _ _).trans (hu k)
  rw [dual, ← this, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hf), one_mulVec]

theorem inj_of_det {b : ι → κ → ℝ} {f : κ → ι} (hf : (rowM b f).det ≠ 0) :
    Function.Injective f := by
  intro k l h
  by_contra hkl
  exact hf (Matrix.det_zero_of_row_eq hkl (by ext l; simp [rowM, h]))

/-- Points in a proper subspace spanned by some of the vectors. -/
def bad (b : ι → κ → ℝ) : Set (κ → ℝ) :=
  ⋃ T ∈ {T : Set ι | Submodule.span ℝ (b '' T) ≠ ⊤}, (Submodule.span ℝ (b '' T) : Set (κ → ℝ))

omit [DecidableEq κ] in
theorem volume_bad (b : ι → κ → ℝ) : volume (bad b) = 0 :=
  (measure_biUnion_null_iff (Set.toFinite _).countable).2 fun _ hT =>
    Measure.addHaar_submodule volume _ hT

omit [DecidableEq κ] in
theorem span_top_of_notMem {b : ι → κ → ℝ} {x : κ → ℝ} (hx : x ∉ bad b) {T : Set ι}
    (h : x ∈ Submodule.span ℝ (b '' T)) : Submodule.span ℝ (b '' T) = ⊤ := by
  by_contra hT
  exact hx (mem_biUnion (show T ∈ {T : Set ι | Submodule.span ℝ (b '' T) ≠ ⊤} from hT) h)

omit [DecidableEq κ] in
theorem sum_mem_span (b : ι → κ → ℝ) (c : ι → ℝ) :
    ∑ i, c i • b i ∈ Submodule.span ℝ (b '' {i | c i ≠ 0}) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h : c i = 0
  · simp [h]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)

omit [Fintype ι] [DecidableEq κ] in
theorem sum_comp_inj [Fintype ι] {M : Type*} [AddCommMonoid M] {f : κ → ι}
    (hf : Function.Injective f) (g : ι → M) (hg : ∀ i, (∀ k, f k ≠ i) → g i = 0) :
    ∑ k, g (f k) = ∑ i, g i := by
  classical
  rw [← Finset.sum_image (f := g) (s := Finset.univ) (g := f) (fun a _ b _ h => hf h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hg i fun k hk => ?_
  exact hi (hk ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))

omit [DecidableEq κ] in
theorem sum_exchange [DecidableEq ι] {M : Type*} [AddCommGroup M] [Module ℝ M] (f : κ → ι)
    (β : κ → ℝ) (j : ι) (g : ι → M) :
    ∑ i, ((if i = j then 1 else 0) - ∑ k, if f k = i then β k else 0 : ℝ) • g i =
      g j - ∑ k, β k • g (f k) := by
  simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  simp

/-- Every generic point of the polytope lies in the simplex of a facet. -/
theorem exists_facet {b : ι → κ → ℝ} {R : ι → ℝ} (hR : ∀ i, 0 < R i) {x : κ → ℝ}
    (hx : x ∈ poly R b) (hxb : x ∉ bad b) : ∃ f, Facet b R f ∧ x ∈ poly (R ∘ f) (b ∘ f) := by
  classical
  let C : Set (ι → ℝ) :=
    {c | (∀ i, 0 ≤ c i) ∧ ∑ i, c i • b i = x ∧ LinearIndepOn ℝ b {i | c i ≠ 0}}
  have hCfin : C.Finite := by
    refine Set.Finite.of_injOn (f := fun c : ι → ℝ => {i | c i ≠ 0}) (t := univ)
      (fun _ _ => mem_univ _) ?_ (Set.toFinite _)
    intro c hc d hd hcd
    simp only at hcd
    have h1 : ∑ i, (c i - d i) • b i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hc.2.1, hd.2.1, sub_self]
    have h2 : ∀ i, i ∉ {i | c i ≠ 0} → c i - d i = 0 := by
      intro i hi
      have hi' : i ∉ {i | d i ≠ 0} := by rwa [← hcd]
      simp only [mem_ofPred_eq, not_not] at hi hi'
      rw [hi, hi', sub_zero]
    have h3 := (linearIndepOn_iff'.1 hc.2.2) (Finset.univ.filter fun i => c i ≠ 0)
      (fun i => c i - d i) (by intro i; simp) (by
        rw [← h1]
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        rw [h2 i (by simpa using hi), zero_smul])
    funext i
    by_cases hi : c i ≠ 0
    · exact sub_eq_zero.1 (h3 i (by simpa using hi))
    · exact sub_eq_zero.1 (h2 i hi)
  obtain ⟨c₁, hc₁, hcost₁, hxc₁⟩ := hx
  have red : ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i • b i = x →
      ∃ c' ∈ C, ∑ i, c' i * R i ≤ ∑ i, c i * R i := by
    intro c hc hcx
    obtain ⟨c', a1, a2, a3, a4⟩ := exists_indep_support (b := b) hR _ c hc le_rfl
    exact ⟨c', ⟨a1, a2.trans hcx, a4⟩, a3⟩
  obtain ⟨c₂, hc₂, hcost₂⟩ := red c₁ hc₁ hxc₁
  obtain ⟨c, hcC, hmin⟩ := Set.exists_min_image C (fun c => ∑ i, c i * R i) hCfin ⟨c₂, hc₂⟩
  obtain ⟨hc0, hcx, hli⟩ := hcC
  have hspan : Submodule.span ℝ (b '' {i | c i ≠ 0}) = ⊤ :=
    span_top_of_notMem hxb (hcx ▸ sum_mem_span b c)
  -- the support is a basis
  have hli' : LinearIndependent ℝ (fun i : {i | c i ≠ 0} => b i) := hli
  let B := Module.Basis.mk hli' (by rw [← hspan, image_eq_range])
  have hcard : Fintype.card κ = Fintype.card {i | c i ≠ 0} := by
    have := Module.finrank_eq_card_basis B
    simpa using this
  let e : κ ≃ {i | c i ≠ 0} := Fintype.equivOfCardEq hcard
  let f : κ → ι := fun k => (e k : ι)
  have hfinj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hfr : ∀ i, c i ≠ 0 → ∃ k, f k = i := fun i hi => ⟨e.symm ⟨i, hi⟩, by simp [f]⟩
  have hfdet : (rowM b f).det ≠ 0 := by
    have h1 : LinearIndependent ℝ (rowM b f).row := hli'.comp e e.injective
    have h2 := Matrix.linearIndependent_rows_iff_isUnit.1 h1
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h2).ne_zero
  have hzero : ∀ i, (∀ k, f k ≠ i) → c i = 0 := fun i h => by
    by_contra h'
    obtain ⟨k, hk⟩ := hfr i h'
    exact h k hk
  refine ⟨f, ⟨hfdet, fun j => ?_⟩, ⟨c ∘ f, fun k => hc0 _, ?_, ?_⟩⟩
  · by_contra hj
    push Not at hj
    set u := dual b R f with hu
    let β : κ → ℝ := b j ᵥ* (rowM b f)⁻¹
    have hβ : ∑ k, β k • b (f k) = b j := by
      have : β ᵥ* rowM b f = b j := by
        simp only [β]
        rw [vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hfdet), vecMul_one]
      rw [← this]
      ext l; simp [vecMul, dotProduct, rowM]
    have hβR : ∑ k, β k * R (f k) = u ⬝ᵥ b j := by
      rw [← hβ, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dotProduct_smul, smul_eq_mul, dual_dot hfdet]
    let d : ι → ℝ := fun i => (if i = j then 1 else 0) - ∑ k, if f k = i then β k else 0
    have hneg : ∀ i, d i < 0 → 0 < c i := by
      intro i hi
      refine lt_of_le_of_ne (hc0 i) fun h => ?_
      have : ∑ k, (if f k = i then β k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => if_neg fun hk => ?_
        exact (e k).2 (by rw [show ((e k : _) : ι) = i from hk]; exact h.symm)
      simp only [d, this, sub_zero] at hi
      split_ifs at hi <;> linarith
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ c i + ε * d i := by
      rw [eventually_all]
      intro i
      rcases lt_or_ge (d i) 0 with h | h
      · have ht : Tendsto (fun ε : ℝ => c i + ε * d i) (𝓝[>] 0) (𝓝 (c i)) := by
          have : Tendsto (fun ε : ℝ => c i + ε * d i) (𝓝 0) (𝓝 (c i + 0 * d i)) :=
            Continuous.tendsto (by fun_prop) 0
          rw [zero_mul, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact (ht.eventually (lt_mem_nhds (hneg i h))).mono fun _ => le_of_lt
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have := hc0 i
        have : 0 ≤ ε := le_of_lt hε
        positivity
    obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hε0 : 0 < ε := hε0
    obtain ⟨c', hc'C, hc'⟩ := red (fun i => c i + ε * d i) hε (by
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [sum_exchange f β j b, hβ, sub_self, smul_zero, add_zero, hcx])
    have h1 := hmin c' hc'C
    have h2 : ∑ i, (c i + ε * d i) * R i = ∑ i, c i * R i + ε * (R j - u ⬝ᵥ b j) := by
      have := sum_exchange f β j R
      simp only [smul_eq_mul] at this
      rw [← hβR, ← this, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at hc'
    have : ε * (R j - u ⬝ᵥ b j) < 0 := mul_neg_of_pos_of_neg hε0 (by linarith)
    linarith
  · have := sum_comp_inj hfinj (fun i => c i * R i) (fun i hi => by rw [hzero i hi, zero_mul])
    simp only [Function.comp_apply]
    rw [this]
    exact (hmin c₂ hc₂).trans (hcost₂.trans hcost₁)
  · have := sum_comp_inj hfinj (fun i => c i • b i) (fun i hi => by rw [hzero i hi, zero_smul])
    simp only [Function.comp_apply]
    rw [this, hcx]

end LpZonoid

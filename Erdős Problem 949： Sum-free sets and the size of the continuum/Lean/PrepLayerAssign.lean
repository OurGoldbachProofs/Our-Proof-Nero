import PrepLayerSlice
open FirstOrder FirstOrder.Language Erdos1127
open scoped FirstOrder Classical
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
namespace E949.Layer
variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

theorem change_layer (D : M) {θ I p i a : M} (hθ : regularOn θ I)
    (hseq : IsFuncM θ (domM θ) (ranM θ)) (hi : i ∈ₘ I) (hi' : i ∈ₘ domM θ)
    (hp : p ∈ₘ (slicePoset D hθ).P)
    (ha : IsLayerCond (θ ⬝ₘ i) (θ ⬝ₘ i) D a) (sub : (p ⬝ₘ i) ⊆ₘ a) :
    ∃ q, q ∈ₘ (slicePoset D hθ).P ∧ ple (slicePoset D hθ) q p ∧
      (q ⬝ₘ i) = a ∧ ∀ j, j ∈ₘ I → j ≠ i → (q ⬝ₘ j) = (p ⬝ₘ j) := by
  let f : M → M := fun j => if j = i then a else p ⬝ₘ j
  have df : DefFn1 M f := by
    have h := ((Def2.of_def1_left (Def1.eq_const i)).and (Def2.of_def1_right (Def1.eq_const a))).or
      ((Def2.of_def1_left (Def1.eq_const i).not).and (DefFn2.fix_left defFn2_appM p))
    exact h.iff_of_equiv fun j b => by by_cases eq : j = i; simp [f,eq,eq_comm]; simp [f,eq]
  have c := (mem_slicePoset_iff D hθ).mp hp
  have val : ∀ j, j ∈ₘ I → f j ∈ₘ ambient D θ := by
    intro j hj
    by_cases h : j = i
    · simpa [f,h] using cond_ambient hi' ha hseq
    · simpa [f,h] using appM_mem c.1 hj
  have hq : mkFuncM I df ∈ₘ (slicePoset D hθ).P := by
    refine (mem_slicePoset_iff D hθ).mpr ⟨isFuncM_mkFuncM df val,fun j hj => ?_⟩
    rw [appM_mkFuncM df val hj]
    by_cases h : j = i
    · simpa [f,h] using ha
    · simpa [f,h] using c.2 j hj
  refine ⟨_,hq,(ple_slicePoset_iff D hθ hq hp).mpr ?_,by rw [appM_mkFuncM df val hi];simp [f],?_⟩
  · intro j hj
    rw [appM_mkFuncM df val hj]
    by_cases h : j = i
    · simpa [f,h] using sub
    · simpa [f,h] using subM_refl (p ⬝ₘ j)
  · intro j hj ne
    rw [appM_mkFuncM df val hj];simp [f,ne]

theorem assign_layer (D : M) {θ I p i A b : M} (hθ : regularOn θ I)
    (hseq : IsFuncM θ (domM θ) (ranM θ)) (hi : i ∈ₘ I) (hi' : i ∈ₘ domM θ)
    (hp : p ∈ₘ (slicePoset D hθ).P)
    (hA : A ⊆ₘ D) (small : CardLtM A (θ ⬝ₘ i))
    (fresh : ∀ x, x ∈ₘ A → ¬ x ∈ₘ domM (p ⬝ₘ i)) (hb : b ∈ₘ (θ ⬝ₘ i)) :
    ∃ q, q ∈ₘ (slicePoset D hθ).P ∧ ple (slicePoset D hθ) q p ∧
      (∀ x, x ∈ₘ A → opairM x b ∈ₘ (q ⬝ₘ i)) ∧
      ∀ j, j ∈ₘ I → j ≠ i → (q ⬝ₘ j) = (p ⬝ₘ j) := by
  have df := DefFn1.const b
  have hf : IsFuncM (mkFuncM A df) A (θ ⬝ₘ i) := isFuncM_mkFuncM df (fun _ _ => hb)
  have dom : domM (mkFuncM A df) = A := by
    apply extM; intro x
    constructor
    · intro h
      obtain ⟨y,hy⟩ := mem_domM.mp h
      exact (opairM_mem_prodM.mp (hf.1 _ hy)).1
    · intro h
      exact mem_domM.mpr ⟨_,opairM_appM_mem hf h⟩
  have inf := (hθ i hi).1
  have hc : IsLayerCond (θ ⬝ₘ i) (θ ⬝ₘ i) D (mkFuncM A df) := by
    unfold IsLayerCond; rw [dom]; exact ⟨hf,hA,small⟩
  have orig := ((mem_slicePoset_iff D hθ).mp hp).2 i hi
  obtain ⟨h,r,_⟩ := layer_union_compat inf ((mem_layerPoset_iff inf).mpr orig)
    ((mem_layerPoset_iff inf).mpr hc) (fun x hx hx' => (fresh x (dom ▸ hx') hx).elim)
  obtain ⟨q,hq,le,eq,other⟩ := change_layer D hθ hseq hi hi' hp
    ((mem_layerPoset_iff inf).mp h) ((ple_layerPoset_iff inf h ((mem_layerPoset_iff inf).mpr orig)).mp r)
  refine ⟨q,hq,le,?_,other⟩
  intro x hx
  rw [eq]
  apply mem_unionM.mpr
  right
  have hh := opairM_appM_mem hf hx
  rwa [appM_mkFuncM df (fun _ _ => hb) hx] at hh

#print axioms assign_layer
end E949.Layer


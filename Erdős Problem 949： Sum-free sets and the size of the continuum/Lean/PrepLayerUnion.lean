import PrepLayerSlice
open FirstOrder FirstOrder.Language Erdos1127
open scoped FirstOrder Classical
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
namespace E949.Layer
variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]

theorem slice_union (D : M) {θ I p q : M} (hθ : regularOn θ I)
    (hp : p ∈ₘ (slicePoset D hθ).P) (hq : q ∈ₘ (slicePoset D hθ).P)
    (agr : ∀ i, i ∈ₘ I → ∀ a : M, a ∈ₘ domM (p ⬝ₘ i) → a ∈ₘ domM (q ⬝ₘ i) →
      ((p ⬝ₘ i) ⬝ₘ a) = ((q ⬝ₘ i) ⬝ₘ a)) :
    ∃ r, r ∈ₘ (slicePoset D hθ).P ∧ ple (slicePoset D hθ) r p ∧ ple (slicePoset D hθ) r q ∧ ∀ i, i ∈ₘ I → (r ⬝ₘ i) = ((p ⬝ₘ i) ∪ₘ (q ⬝ₘ i)) := by
  have pc := (mem_slicePoset_iff D hθ).mp hp
  have qc := (mem_slicePoset_iff D hθ).mp hq
  have uf := DefFn1.comp2 (DefFn2.fix_left defFn2_appM p) (DefFn2.fix_left defFn2_appM q) defFn2_unionM
  have val : ∀ i : M, i ∈ₘ I → ((p ⬝ₘ i) ∪ₘ (q ⬝ₘ i)) ∈ₘ ambient D θ := by
    intro i hi
    apply mem_powersetM.mpr
    intro z hz
    exact (mem_unionM.mp hz).elim ((mem_powersetM.mp (appM_mem pc.1 hi)) z)
      ((mem_powersetM.mp (appM_mem qc.1 hi)) z)
  let r := mkFuncM I uf
  have eq : ∀ i, i ∈ₘ I → (r ⬝ₘ i) = ((p ⬝ₘ i) ∪ₘ (q ⬝ₘ i)) :=
    fun i hi => appM_mkFuncM uf val hi
  have hr : r ∈ₘ (slicePoset D hθ).P := by
    refine (mem_slicePoset_iff D hθ).mpr ⟨isFuncM_mkFuncM uf val,fun i hi => ?_⟩
    rw [eq i hi]
    have inf := (hθ i hi).1
    exact (mem_layerPoset_iff inf).mp (layer_union_compat inf
      ((mem_layerPoset_iff inf).mpr (pc.2 i hi)) ((mem_layerPoset_iff inf).mpr (qc.2 i hi)) (agr i hi)).1
  refine ⟨r,hr,(ple_slicePoset_iff D hθ hr hp).mpr ?_,(ple_slicePoset_iff D hθ hr hq).mpr ?_,eq⟩
  · intro i hi
    rw [eq i hi]
    exact fun _ hz => mem_unionM.mpr (Or.inl hz)
  · intro i hi
    rw [eq i hi]
    exact fun _ hz => mem_unionM.mpr (Or.inr hz)


#print axioms slice_union
end E949.Layer




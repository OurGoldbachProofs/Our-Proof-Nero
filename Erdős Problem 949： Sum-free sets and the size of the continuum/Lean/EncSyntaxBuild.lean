import EncSyntax

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
open E949.Iso E949.Syntax949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {D U V S T f : M} {add : M → M → M} {had : DefFn2 M add}

theorem syntax_mem (hU : U ∈ₘ D) (sub : S ⊆ₘ U) :
    opairM U S ∈ₘ syntaxUniverse D :=
  opairM_mem_prodM.mpr ⟨hU,mem_powersetM.mpr
    (fun z hz => mem_sUnionM.mpr ⟨U,hU,sub z hz⟩)⟩

theorem generated_base (hU : U ∈ₘ D) (sub : S ⊆ₘ U)
    (base : IsFiniteM S ∨ S = U) : GeneratedM add had D U S := by
  apply least_step (F := emptyM M) isFiniteM_empty
    (fun x hx => (notMem_emptyM x hx).elim) (syntax_mem hU sub)
  simp only [syntaxStep,fstM_opairM,sndM_opairM]
  exact ⟨sub,base.elim Or.inl (fun h => Or.inr (Or.inl h))⟩

theorem generated_binary {Z : M} (hU : U ∈ₘ D)
    (hs : GeneratedM add had D U S) (ht : GeneratedM add had D U T)
    (sub : Z ⊆ₘ U) (law : Z = S ∪ₘ T ∨ Z = S ∩ₘ T) : GeneratedM add had D U Z := by
  let F := insertM (opairM U S) (insertM (opairM U T) (emptyM M))
  apply least_step (F := F) (isFiniteM_insert (isFiniteM_insert isFiniteM_empty)) _ (syntax_mem hU sub)
  · simp only [syntaxStep,fstM_opairM,sndM_opairM]
    refine ⟨sub,Or.inr (Or.inr (Or.inl ⟨opairM U S,opairM U T,
      mem_insertM.mpr (Or.inl rfl),mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inl rfl))),
      fstM_opairM _ _,fstM_opairM _ _,?_⟩))⟩
    simpa only [sndM_opairM] using law
  · intro z hz
    rcases mem_insertM.mp hz with rfl|h
    · exact hs
    rcases mem_insertM.mp h with rfl|h
    · exact ht
    · exact (notMem_emptyM z h).elim

private theorem generated_unary {Z : M} (hV : V ∈ₘ D)
    (hs : GeneratedM add had D U S) (sub : Z ⊆ₘ V)
    (law : ∀ L, opairM U S ∈ₘ L → syntaxStep add had L (opairM V Z)) :
    GeneratedM add had D V Z := by
  refine least_step (F := insertM (opairM U S) (emptyM M)) (isFiniteM_insert isFiniteM_empty)
    ?_ (syntax_mem hV sub) (law _ (mem_insertM.mpr (Or.inl rfl)))
  intro z hz
  rcases mem_insertM.mp hz with rfl|h
  · exact hs
  · exact (notMem_emptyM z h).elim

theorem generated_hull (hU : U ∈ₘ D) (hs : GeneratedM add had D U S) :
    GeneratedM add had D U (dyHullM U add had S) := by
  apply generated_unary hU hs (dyHullM_sub _ _ _ _)
  intro L hL
  simp only [syntaxStep,fstM_opairM,sndM_opairM]
  refine ⟨dyHullM_sub _ _ _ _,Or.inr (Or.inr (Or.inr (Or.inl ⟨opairM U S,hL,fstM_opairM _ _,?_⟩)))⟩
  rw [sndM_opairM]

theorem generated_image (hV : V ∈ₘ D) (hs : GeneratedM add had D U S)
    (hf : MidMapM U V add add f) (sub : affineImageM f S ⊆ₘ V) :
    GeneratedM add had D V (affineImageM f S) := by
  apply generated_unary hV hs sub
  intro L hL
  simp only [syntaxStep,fstM_opairM,sndM_opairM]
  refine ⟨sub,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨opairM U S,f,hL,?_,?_⟩))))⟩
  · rwa [fstM_opairM]
  · rw [sndM_opairM]

theorem generated_preimage (hV : V ∈ₘ D) (hs : GeneratedM add had D U S)
    (hf : MidMapM V U add add f) :
    GeneratedM add had D V (affinePreimageM (opairM V f) S) := by
  apply generated_unary hV hs (affinePreimageM_sub _ _ _)
  intro L hL
  simp only [syntaxStep,fstM_opairM,sndM_opairM]
  refine ⟨affinePreimageM_sub _ _ _,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨opairM U S,f,hL,?_,?_⟩))))⟩
  · rwa [fstM_opairM]
  · rw [sndM_opairM]

#print axioms generated_binary
#print axioms generated_preimage
end E949.Enc

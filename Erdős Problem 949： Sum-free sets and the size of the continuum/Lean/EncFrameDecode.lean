import EncFrameBuild
import EncVectorInternal
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α]

theorem decodeFrame (wf : WellFounded (L_ZFC.Mem (M := M)))
    {K O V Q a : M} {ord : α → M} {rat : ℚ → M}
    (ho : Set.range ord = members O)
    (hr : Function.Injective rat) (hq : Set.range rat = members Q)
    (hv : ∀ v : M, v ∈ₘ V → VectorM K Q (rat 0) v)
    (ha : a ∈ₘ FrameDomain K O V)
    (hs : ∀ v : M, v ∈ₘ fSpec a → domM v ⊆ₘ fCoord a) :
    ∃ X : Frame α, RepFrame ord rat a X := by
  classical
  obtain ⟨E,h,r,f,S,rfl,hE,hh,hrk,hf,hS⟩ := mem_frameDomain.mp ha
  simp only [fSpec_pack, fCoord_pack] at hs
  let I := ↥(members E)
  let lab : I → M := Subtype.val
  have inj : Function.Injective lab := Subtype.val_injective
  have coord : ∀ i : M, i ∈ₘ E ↔ ∃ j, lab j = i :=
    fun i => ⟨fun hi => ⟨⟨i,hi⟩,rfl⟩,fun ⟨j,e⟩ => e ▸ j.property⟩
  have rang : Set.range lab = members E := Set.ext fun i => (coord i).symm
  letI : Fintype I := ((finite_absolute wf E).mp (mem_finSubM.mp hE).2).fintype
  have ht : ∀ i : I, ∃ o, ord o = h ⬝ₘ lab i :=
    fun i => (Set.ext_iff.mp ho _).mpr (appM_mem hh i.property)
  have pairs : ∀ i j : I, ∃ o, ord o = r ⬝ₘ opairM (lab i) (lab j) :=
    fun i j => (Set.ext_iff.mp ho _).mpr
      (appM_mem hrk (opairM_mem_prodM.mpr ⟨i.property,j.property⟩))
  choose H Hval using ht
  choose R Rval using pairs
  let C := fun i j : I => {k : I | opairM (opairM (lab i) (lab j)) (lab k) ∈ₘ f}
  let T := {x : I → ℚ | ∃ v : M, v ∈ₘ S ∧ members v = Graph lab rat x}
  let X : Frame α := ⟨I,inferInstance,H,R,C,T⟩
  have spec : ∀ v : M, v ∈ₘ S ↔ ∃ x ∈ T, members v = Graph lab rat x := by
    intro v
    constructor
    · intro hvs
      obtain ⟨fin,sub,unq⟩ := hv v (hS _ hvs)
      have fg : VectorM E Q (rat 0) v := by
        refine ⟨fin,?_,unq⟩
        intro p hp
        obtain ⟨i,_,q,hq,rfl⟩ := mem_prodM.mp (sub _ hp)
        exact opairM_mem_prodM.mpr ⟨hs v hvs _ (mem_domM.mpr ⟨q,hp⟩),hq⟩
      obtain ⟨x,_,eq⟩ := graph_of_vector wf inj hr rang hq fg
      exact ⟨x,⟨v,hvs,eq⟩,eq⟩
    · rintro ⟨x,⟨w,hw,ew⟩,ev⟩
      rwa [graph_unique lab rat ev ew]
  refine ⟨X,⟨⟨lab,inj,?_,?_,?_,?_,?_⟩⟩⟩
  · rw [fCoord_pack]; exact coord
  · intro i; unfold fHt; rw [fHeight_pack]; exact (Hval i).symm
  · intro i j; unfold fPair; rw [fRank_pack]; exact (Rval i j).symm
  · intro i j k; unfold fCl; rw [fClose_pack]; rfl
  · rw [fSpec_pack]; exact spec
#print axioms decodeFrame
end
end E949.Enc

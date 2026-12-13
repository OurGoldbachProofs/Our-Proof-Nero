import EncPosetMerge
import HistoryEnlarge
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Enc.RealizesPieces
open E949.External E949.Restriction
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι α : Type} [LinearOrder α] [OrderBot α]
    {idx : ι → M} {rat : ℚ → M} {data : Data ι α} {K A V : M}
    (R : RealizesPieces idx rat data A)

include R

theorem enlarge (wf : WellFounded (L_ZFC.Mem (M := M)))
    (ki : Set.range idx = members K) (p : M) (hp : p ∈ₘ A)
    {D : M} (hd : D ∈ₘ finSubM K) : opairM (fstM p ∪ₘ D) (sndM p) ∈ₘ A := by
  obtain ⟨P,rep,h⟩ := (R.codes p).mp hp
  obtain ⟨sub,fin⟩ := mem_finSubM.mp hd
  have df := (finite_absolute wf D).mp fin
  have ex : ∀ i : members D, ∃ j, idx j = i.val := fun i => by
    have hs : i.val ∈ members K := sub _ i.property
    rw [← ki] at hs
    exact hs
  choose g hg using ex
  letI : Finite (members D) := df
  have him : idx '' Set.range g = members D := by
    ext i
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      rw [hg]
      exact j.property
    · intro hi
      exact ⟨_,⟨⟨i,hi⟩,rfl⟩,hg ⟨i,hi⟩⟩
  obtain ⟨Q,hQ,_,eq,sp⟩ := h.add_coords (Set.finite_range g)
  apply (R.codes _).mpr
  refine ⟨Q,?_,hQ⟩
  rw [RepPiece,fstM_opairM,sndM_opairM,eq,sp,Set.image_union,← rep.2.1,him]
  refine ⟨rfl,?_,rep.2.2⟩
  ext i
  exact mem_unionM

theorem ple_enlarge (F : Family A V) (wf : WellFounded (L_ZFC.Mem (M := M)))
    (ki : Set.range idx = members K) (p : M) (hp : p ∈ₘ A)
    {D : M} (hd : D ∈ₘ finSubM K) : ple F.poset (opairM (fstM p ∪ₘ D) (sndM p)) p := by
  apply (F.ple_iff (R.enlarge wf ki p hp hd) hp).mpr
  rw [ExtendsM,fstM_opairM,sndM_opairM]
  exact ⟨fun _ h => mem_unionM.mpr (Or.inl h),fun _ _ => Iff.rfl⟩

#print axioms ple_enlarge
end E949.Enc.RealizesPieces

import EncRatSize
import HistoryEmpty
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder Classical
namespace E949.Enc
open E949.External E949.Restriction E949.Restriction.Padding E949.History

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι α : Type} [LinearOrder α] [OrderBot α]
    {K A : M} {idx : ι → M} {data : Data ι α}

/-- A finite support with empty spectrum represents a valid condition. -/
theorem RealizesPieces.blank {r : ℚ → M} (R : RealizesPieces idx r data A)
    {D : Set ι} (fin : D.Finite) {E : M} (he : members E = idx '' D) :
    opairM E (emptyM M) ∈ₘ A := by
  let P : Piece ι := ⟨D,fin,∅⟩
  have blank : (frame data P).spectrum = ∅ := Set.image_empty _
  refine (R.codes _).mpr ⟨P,?_,?_,?_,?_⟩
  · refine ⟨by rw [fstM_opairM,sndM_opairM],by rw [fstM_opairM]; exact he,?_⟩
    intro x
    rw [sndM_opairM]
    exact ⟨fun h => (notMem_emptyM _ h).elim,fun ⟨_,h,_⟩ => h.elim⟩
  · exact fun _ h => h.elim
  · letI := (frame data P).finite
    refine ⟨_,(Fintype.equivFin (frame data P).coord).symm,?_⟩
    rw [blank,Set.image_empty]
    simpa using (Syntax949.finite (∅ : Finset (Syntax949.Space (Fintype.card (frame data P).coord))))
  · exact empty_condition blank

theorem RealizesPieces.card_lower {r : ℚ → M} (R : RealizesPieces idx r data A)
    (ki : Set.range idx = members K) : CardLeM K A := by
  have hd : DefFn1 M (fun x => opairM (singM x) (emptyM M)) :=
    defFn1_singM.comp2 (DefFn1.const (emptyM M)) defFn2_opairM
  have maps : ∀ x : M, x ∈ₘ K → opairM (singM x) (emptyM M) ∈ₘ A := by
    intro x hx
    obtain ⟨i,rfl⟩ := (Set.ext_iff.mp ki x).mpr hx
    apply R.blank (Set.finite_singleton i)
    ext z
    rw [Set.image_singleton]
    exact mem_singM
  refine ⟨mkFuncM K hd,isFuncM_mkFuncM hd maps,?_⟩
  intro x hx y hy eq
  rw [appM_mkFuncM hd maps hx,appM_mkFuncM hd maps hy] at eq
  exact singM_inj (opairM_inj eq).1

theorem RealizesPieces.card_exact (F : CompleteOrderedFieldM M)
    (wf : WellFounded (L_ZFC.Mem (M := M))) (R : RealizesPieces idx (rat F) data A)
    (hi : Function.Injective idx) (ki : Set.range idx = members K)
    (hk : IsInfCardinalM K) : CardEqM A K :=
  cardLeM_antisymm (RealizesPieces.card_bound F wf R hi ki hk) (R.card_lower ki)

#print axioms RealizesPieces.card_exact
end E949.Enc

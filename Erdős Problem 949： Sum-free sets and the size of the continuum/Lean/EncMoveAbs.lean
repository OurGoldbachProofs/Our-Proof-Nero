import EncMoveCases
import EncMoveCoord
import EncDangerAbs
import EncBranchAbs
import EncBranchTable
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Restriction E949.Restriction.Padding
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

open E949.History E949.Ranked
variable {α : Type} [LinearOrder α] [OrderBot α] {ord : α → M} {rat : ℚ → M}
variable {a b l r : M} {X Y : Frame α}

set_option maxHeartbeats 1600000 in
theorem moveM_iff (wf : WellFounded (L_ZFC.Mem (M := M)))
    (A : FrameRep ord rat a X) (B : FrameRep ord rat b Y)
    (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j) (bot : ord ⊥ = emptyM M)
    (ri : Function.Injective rat)
    (P : Iso.Presentation M (X.coord → ℚ)) (Q : Iso.Presentation M (Y.coord → ℚ))
    (xp : ∀ x, members (P.e x) = Graph A.lab rat x)
    (yp : ∀ y, members (Q.e y) = Graph B.lab rat y)
    {V : M → M} (vp : V a = P.U) (vq : V b = Q.U) (ad : P.add = Q.add) :
    MoveM V P.add P.definable a b ↔ fullMove X Y := by
  unfold MoveM
  rw [vp,vq]
  constructor
  · rintro ⟨_,l,r,hl,hr,bl,br,eq,h⟩
    obtain ⟨φ,⟨il,el⟩,_⟩ := decode_inj A B hl
    obtain ⟨ψ,⟨ir,er⟩,_⟩ := decode_inj A B hr
    obtain ⟨L,hL⟩ := exists_send il
    obtain ⟨R,hR⟩ := exists_send ir
    exact ⟨φ,ψ,L,R,hL,hR,(branchM_iff A B bot lo il el).mp bl,
      (branchM_iff A B bot lo ir er).mp br,(coord_union_iff A B hl hr el er).mp eq,
      (move_cases wf A B lo bot ri P Q xp yp ad il ir el er hL hR).mp h⟩
  · rintro ⟨φ,ψ,L,R,hL,hR,bl,br,eq,h⟩
    have il := inj_of_relabels hL
    have ir := inj_of_relabels hR
    obtain ⟨l,hl,el⟩ := encode_inj A B φ il
    obtain ⟨r,hr,er⟩ := encode_inj A B ψ ir
    have ht : CodedSpec B.lab rat (fSpec b) Y.spectrum := B.spec
    exact ⟨fun _ hv => ht.supports hv (fun i => (B.coord _).mpr ⟨i,rfl⟩),
      l,r,hl,hr,(branchM_iff A B bot lo il el).mpr bl,
      (branchM_iff A B bot lo ir er).mpr br,(coord_union_iff A B hl hr el er).mpr eq,
      (move_cases wf A B lo bot ri P Q xp yp ad il ir el er hL hR).mpr h⟩
#print axioms moveM_iff
end
end E949.Enc

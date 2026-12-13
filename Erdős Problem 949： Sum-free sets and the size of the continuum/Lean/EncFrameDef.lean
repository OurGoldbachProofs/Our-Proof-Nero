import EncFrame
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α]
theorem def_fCoord : DefFn1 M fCoord :=
  defFn1_fstM

theorem def_fHeight : DefFn1 M fHeight :=
  defFn1_sndM.comp (defFn1_fstM)

theorem def_fRank : DefFn1 M fRank :=
  defFn1_sndM.comp (defFn1_sndM.comp (defFn1_fstM))

theorem def_fClose : DefFn1 M fClose :=
  defFn1_sndM.comp (defFn1_sndM.comp (defFn1_sndM.comp (defFn1_fstM)))

theorem def_fSpec : DefFn1 M fSpec :=
  defFn1_sndM.comp (defFn1_sndM.comp (defFn1_sndM.comp (defFn1_sndM)))

theorem def_fHt : DefFn2 M fHt :=
  by
    have h := DefFn1.comp2 (defFn1_fstM.comp (def_fHeight (M := M))) defFn1_sndM defFn2_appM
    exact fn₂ (f := fHt) h

theorem def_fPair {a i j : M → M} (ha : DefFn1 M a) (hi : DefFn1 M i) (hj : DefFn1 M j) :
    DefFn1 M (fun x => fPair (a x) (i x) (j x)) :=
  DefFn1.comp2 (ha.comp def_fRank) (hi.comp2 hj defFn2_opairM) defFn2_appM

theorem def_fCl {a i j k : M → M} (ha : DefFn1 M a) (hi : DefFn1 M i) (hj : DefFn1 M j)
    (hk : DefFn1 M k) : Def1 M (fun x => fCl (a x) (i x) (j x) (k x)) :=
  comp₂ Def2.mem ((hi.comp2 hj defFn2_opairM).comp2 hk defFn2_opairM) (ha.comp def_fClose)
@[simp] theorem fCoord_pack (E h r f S : M) : fCoord (packFrame E h r f S) = E := by
  simp [fCoord,packFrame,fstM_opairM,sndM_opairM]
@[simp] theorem fHeight_pack (E h r f S : M) : fHeight (packFrame E h r f S) = h := by
  simp [fHeight,packFrame,fstM_opairM,sndM_opairM]
@[simp] theorem fRank_pack (E h r f S : M) : fRank (packFrame E h r f S) = r := by
  simp [fRank,packFrame,fstM_opairM,sndM_opairM]
@[simp] theorem fClose_pack (E h r f S : M) : fClose (packFrame E h r f S) = f := by
  simp [fClose,packFrame,fstM_opairM,sndM_opairM]
@[simp] theorem fSpec_pack (E h r f S : M) : fSpec (packFrame E h r f S) = S := by
  simp [fSpec,packFrame,fstM_opairM,sndM_opairM]
end
end E949.Enc

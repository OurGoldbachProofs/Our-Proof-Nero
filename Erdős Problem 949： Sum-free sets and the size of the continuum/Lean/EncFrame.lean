import EncReachFrame
import EncVector
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α]

def packFrame (E h r f S : M) := opairM E (opairM h (opairM r (opairM f S)))
def fCoord (a : M) := fstM a
def fHeight (a : M) := fstM (sndM a)
def fRank (a : M) := fstM (sndM (sndM a))
def fClose (a : M) := fstM (sndM (sndM (sndM a)))
def fSpec (a : M) := sndM (sndM (sndM (sndM a)))
def fHt (a i : M) := fHeight a ⬝ₘ i
def fPair (a i j : M) := fRank a ⬝ₘ opairM i j
def fCl (a i j k : M) := opairM (opairM i j) k ∈ₘ fClose a

structure FrameRep (ord : α → M) (rat : ℚ → M) (a : M) (X : Frame α) where
  lab : X.coord → M
  inj : Function.Injective lab
  coord : ∀ i : M, i ∈ₘ fCoord a ↔ ∃ j, lab j = i
  height : ∀ i, fHt a (lab i) = ord (X.ht i)
  pair : ∀ i j, fPair a (lab i) (lab j) = ord (X.pair i j)
  closure : ∀ i j k, fCl a (lab i) (lab j) (lab k) ↔ k ∈ X.closure i j
  spec : ∀ v : M, v ∈ₘ fSpec a ↔ ∃ x ∈ X.spectrum, members v = Graph lab rat x

def RepFrame (ord : α → M) (rat : ℚ → M) (a : M) (X : Frame α) :=
  Nonempty (FrameRep ord rat a X)
end
end E949.Enc

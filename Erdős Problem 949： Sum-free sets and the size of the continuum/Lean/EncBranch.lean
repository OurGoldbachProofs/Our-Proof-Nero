import EncBranchMap
import EncFrameDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding E949.Restriction E949.Ranked
open scoped FirstOrder Classical
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α] {ord : α → M} {rat : ℚ → M}
variable {a b f l r : M} {X Y : Frame α}

def LowAt (t : M) (D : M) (H : M → M) (P : M → M → M) :=
  emptyM M ∈ₘ t ∧ ∀ i : M, i ∈ₘ D → H i ∈ₘ t ∧ ∀ j : M, j ∈ₘ D → ¬ i = j → P i j ∈ₘ t

def BranchM (a b f : M) :=
  (∀ i : M, i ∈ₘ fCoord a → ∀ j : M, j ∈ₘ fCoord a →
    (fHt a j ∈ₘ fHt a i ↔ fHt b (f ⬝ₘ j) ∈ₘ fHt b (f ⬝ₘ i))) ∧
  (∀ j : M, j ∈ₘ fCoord a → ∀ D : M, D ⊆ₘ fCoord a →
    (LowAt (fHt a j) D (fHt a) (fPair a) ↔
     LowAt (fHt b (f ⬝ₘ j)) D (fun i => fHt b (f ⬝ₘ i)) (fun i k => fPair b (f ⬝ₘ i) (f ⬝ₘ k)))) ∧
  (∀ i : M, i ∈ₘ fCoord a → ∀ j : M, j ∈ₘ fCoord a → ¬ i = j →
    ∀ k : M, k ∈ₘ fCoord a → (fCl a i j k ↔ fCl b (f ⬝ₘ i) (f ⬝ₘ j) (f ⬝ₘ k)))

def CopyTableM (a b l r : M) (strong : Prop) (D : M) :=
  (∀ i : M, i ∈ₘ fCoord a → ∀ j : M, j ∈ₘ fCoord a → (l ⬝ₘ i) = (r ⬝ₘ j) → i = j) ∧
  (∀ i : M, i ∈ₘ fCoord a → (l ⬝ₘ i) = (r ⬝ₘ i) →
   ∀ j : M, j ∈ₘ fCoord a → (l ⬝ₘ j) = (r ⬝ₘ j) → ¬ i = j →
   ∀ k : M, k ∈ₘ fCoord a → ¬ (l ⬝ₘ k) = (r ⬝ₘ k) →
     (¬ fCl b (l ⬝ₘ i) (l ⬝ₘ j) (l ⬝ₘ k)) ∧ ¬ fCl b (l ⬝ₘ i) (l ⬝ₘ j) (r ⬝ₘ k)) ∧
  (∀ i : M, i ∈ₘ fCoord a → ¬ (l ⬝ₘ i) = (r ⬝ₘ i) →
   ∀ j : M, j ∈ₘ fCoord a → ¬ (l ⬝ₘ j) = (r ⬝ₘ j) →
   ∀ k : M, k ∈ₘ fCoord a → (strong ∨ (l ⬝ₘ k) = (r ⬝ₘ k)) →
     (¬ fPair b (l ⬝ₘ i) (r ⬝ₘ j) ∈ₘ fHt b (l ⬝ₘ k)) ∧ ¬ fPair b (l ⬝ₘ i) (r ⬝ₘ j) ∈ₘ fHt b (r ⬝ₘ k)) ∧
  (strong → ∀ i : M, i ∈ₘ fCoord a → fHt b (l ⬝ₘ i) = fHt b (r ⬝ₘ i)) ∧
  (strong → ∀ i : M, i ∈ₘ fCoord a →
    ¬ LowAt (fHt b (l ⬝ₘ i)) D (fHt b) (fPair b) → (l ⬝ₘ i) = (r ⬝ₘ i))
end E949.Enc

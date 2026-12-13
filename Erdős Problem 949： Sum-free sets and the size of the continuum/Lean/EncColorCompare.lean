import EncPosetFrame

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc.FrameInputs
open E949.External
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
  (g : FrameInputs M)

def compare (i j k : M) : Prop :=
  (i = j ∧ g.ht i ∈ₘ g.ht k) ∨ (i ≠ j ∧ g.pair i j ∈ₘ g.ht k)

theorem dcompare : Def3 M g.compare := by
  apply curry₃
  have i := defFn1_fstM.comp (defFn1_fstM (M := M))
  have j := defFn1_fstM.comp (defFn1_sndM (M := M))
  have k := defFn1_sndM.comp g.dht
  exact ((i.eq_fn j).and (comp₂ Def2.mem (i.comp g.dht) k)).or
    ((i.eq_fn j).not.and (comp₂ Def2.mem (i.comp2 j g.dpair) k))

theorem compare_iff {ι α : Type} [LinearOrder α]
    (data : Data ι α) {idx : ι → M} {ord : α → M}
    (hi : Function.Injective idx)
    (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j)
    (ht : ∀ i, g.ht (idx i) = ord (data.ht i))
    (pr : ∀ i j, g.pair (idx i) (idx j) = ord (data.pair i j))
    (i j k : ι) :
    g.compare (idx i) (idx j) (idx k) ↔
      (i = j ∧ data.ht i < data.ht k) ∨ (i ≠ j ∧ data.pair i j < data.ht k) := by
  simp only [compare, ht, pr, lo, ne_eq, hi.eq_iff]

#print axioms compare_iff
end E949.Enc.FrameInputs

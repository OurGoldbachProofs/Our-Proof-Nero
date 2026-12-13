import IsoCode
import HullMid
import Finite949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

def midpointStep (add : M → M → M) (F x : M) : Prop :=
  ∃ y z : M, y ∈ₘ F ∧ z ∈ₘ F ∧ add y z = add x x

theorem def2_midpointStep (add : M → M → M) (had : DefFn2 M add) :
    Def2 M (midpointStep add) := by
  have h : Definable M (fun a : Fin 5 → M =>
      a 2 ∈ₘ a 0 ∧ a 3 ∈ₘ a 0 ∧ add (a 2) (a 3) = a 4 ∧ add (a 1) (a 1) = a 4) :=
    (Definable.mem 2 0).and ((Definable.mem 3 0).and
      ((Definable.reindex (g := (![2,3,4] : Fin 3 → Fin 5)) had).and
        (Definable.reindex (g := (![1,1,4] : Fin 3 → Fin 5)) had)))
  exact (Definable.ex (Definable.ex (Definable.ex h))).iff_of_equiv fun a => by
    change (∃ y z t : M, y ∈ₘ a 0 ∧ z ∈ₘ a 0 ∧ add y z = t ∧ add (a 1) (a 1) = t) ↔
      midpointStep add (a 0) (a 1)
    constructor
    · rintro ⟨y,z,t,hy,hz,e,f⟩
      exact ⟨y,z,hy,hz,e.trans f.symm⟩
    · rintro ⟨y,z,hy,hz,e⟩
      exact ⟨y,z,_,hy,hz,e,rfl⟩

def midpointClosed (add : M → M → M) (V S A : M) : Prop :=
  ∀ x : M, x ∈ₘ V → x ∈ₘ S ∨ midpointStep add A x → x ∈ₘ A

theorem def3_midpointClosed (add : M → M → M) (had : DefFn2 M add) :
    Def3 M (midpointClosed add) := by
  have h : Definable M (fun a : Fin 4 → M =>
      a 3 ∈ₘ a 0 → a 3 ∈ₘ a 1 ∨ midpointStep add (a 2) (a 3) → a 3 ∈ₘ a 2) :=
    (Definable.mem 3 0).imp (((Definable.mem 3 1).or
      (Definable.reindex (g := (![2,3] : Fin 2 → Fin 4)) (def2_midpointStep add had))).imp
        (Definable.mem 3 2))
  exact (Definable.all h).iff_of_equiv fun _ => Iff.rfl

def inMidHull (add : M → M → M) (V S x : M) : Prop :=
  x ∈ₘ V ∧ ∀ A : M, midpointClosed add V S A → x ∈ₘ A

theorem def3_inMidHull (add : M → M → M) (had : DefFn2 M add) :
    Def3 M (inMidHull add) := by
  have h : Definable M (fun a : Fin 4 → M =>
      midpointClosed add (a 0) (a 1) (a 3) → a 2 ∈ₘ a 3) :=
    (Definable.reindex (g := (![0,1,3] : Fin 3 → Fin 4))
      (def3_midpointClosed add had)).imp (Definable.mem 2 3)
  exact ((Definable.mem 2 0).and (Definable.all h)).iff_of_equiv fun _ => Iff.rfl

noncomputable def dyHullM (V : M) (add : M → M → M) (had : DefFn2 M add) (S : M) : M :=
  sepM V (Def1.of_def2_left S (Def2.of_def3_third V
    (show Def3 M (fun a b c => inMidHull add c a b) from
      Definable.reindex (g := (![2,0,1] : Fin 3 → Fin 3)) (def3_inMidHull add had))))

theorem dyHullM_sub (V : M) (add : M → M → M) (had : DefFn2 M add) (S : M) :
    dyHullM V add had S ⊆ₘ V := sepM_sub _

theorem mem_dyHullM (V : M) (add : M → M → M) (had : DefFn2 M add) (S x : M) :
    x ∈ₘ dyHullM V add had S ↔ inMidHull add V S x := by
  rw [dyHullM,mem_sepM]
  exact ⟨fun h => h.2, fun h => ⟨h.1,h⟩⟩

theorem defFn2_dyHullM (add : M → M → M) (had : DefFn2 M add) :
    DefFn2 M (fun V S => dyHullM V add had S) := by
  have h : Definable M (fun a : Fin 4 → M =>
      inMidHull add (a 0) (a 1) (a 3) ↔ a 3 ∈ₘ a 2) :=
    (Definable.reindex (g := (![0,1,3] : Fin 3 → Fin 4))
      (def3_inMidHull add had)).iff (Definable.mem 3 2)
  exact (Definable.all h).iff_of_equiv fun a => by
    change (∀ x : M, inMidHull add (a 0) (a 1) x ↔ x ∈ₘ a 2) ↔
      dyHullM (a 0) add had (a 1) = a 2
    constructor
    · exact fun h' => extM fun x => (mem_dyHullM _ _ _ _ _).trans (h' x)
    · intro he x
      rw [← he,mem_dyHullM]

#print axioms defFn2_dyHullM
end E949.Enc

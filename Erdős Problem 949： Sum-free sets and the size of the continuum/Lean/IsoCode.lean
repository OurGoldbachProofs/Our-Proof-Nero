import Internal949
import Erdos1127.Model.Bridge

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Iso

variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

theorem combine {f g h : N → N → N} (hf : DefFn2 N f) (hg : DefFn2 N g)
    (hh : DefFn2 N h) : DefFn2 N (fun x y => h (f x y) (g x y)) := by
  have d : Definable N (fun a : Fin 5 → N =>
      f (a 0) (a 1) = a 3 ∧ g (a 0) (a 1) = a 4 ∧ h (a 3) (a 4) = a 2) :=
    (Definable.reindex (g := (![0,1,3] : Fin 3 → Fin 5)) hf).and
      ((Definable.reindex (g := (![0,1,4] : Fin 3 → Fin 5)) hg).and
        (Definable.reindex (g := (![3,4,2] : Fin 3 → Fin 5)) hh))
  exact (Definable.ex (Definable.ex d)).iff_of_equiv fun a => by
    constructor
    · rintro ⟨u,v,h1,h2,h3⟩
      change f (a 0) (a 1) = u at h1
      change g (a 0) (a 1) = v at h2
      change h u v = a 2 at h3
      rw [← h1,← h2] at h3
      exact h3
    · intro he
      exact ⟨f (a 0) (a 1),g (a 0) (a 1),rfl,rfl,he⟩

/-- A concrete external realization of an internal additive group. -/
structure Presentation (N : Type*) [L_ZFC.Structure N] [N ⊨ ZFC]
    (X : Type*) [AddCommGroup X] where
  U : N
  e : X → N
  inj : Function.Injective e
  rep : ∀ z, z ∈ₘ U ↔ ∃ x, e x = z
  add : N → N → N
  definable : DefFn2 N add
  law : ∀ x y, add (e x) (e y) = e (x+y)

namespace Presentation
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (A : Presentation N X) (B : Presentation N Y)

theorem mem (x : X) : A.e x ∈ₘ A.U := (A.rep _).mpr ⟨x,rfl⟩

noncomputable def prod : Presentation N (X × Y) where
  U := A.U ×ₘ B.U
  e p := opairM (A.e p.1) (B.e p.2)
  inj := fun _ _ h => Prod.ext (A.inj (opairM_inj h).1) (B.inj (opairM_inj h).2)
  rep := by
    intro z
    constructor
    · intro h
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prodM.mp h
      obtain ⟨a,rfl⟩ := (A.rep x).mp hx
      obtain ⟨b,rfl⟩ := (B.rep y).mp hy
      exact ⟨(a,b),rfl⟩
    · rintro ⟨p,rfl⟩
      exact opairM_mem_prodM.mpr ⟨A.mem p.1,B.mem p.2⟩
  add x y := opairM (A.add (fstM x) (fstM y)) (B.add (sndM x) (sndM y))
  definable := by
    have l : DefFn2 N (fun x _ => fstM x) := Def3.of_def2_02 defFn1_fstM
    have r : DefFn2 N (fun _ y => fstM y) := Def3.of_def2_12 defFn1_fstM
    have u : DefFn2 N (fun x _ => sndM x) := Def3.of_def2_02 defFn1_sndM
    have v : DefFn2 N (fun _ y => sndM y) := Def3.of_def2_12 defFn1_sndM
    exact combine (combine l r A.definable) (combine u v B.definable) defFn2_opairM
  law := by
    intro x y
    simp only [fstM_opairM,sndM_opairM,A.law,B.law,Prod.fst_add,Prod.snd_add]

theorem fst (p : X × Y) : fstM ((A.prod B).e p) = A.e p.1 := fstM_opairM _ _
theorem snd (p : X × Y) : sndM ((A.prod B).e p) = B.e p.2 := sndM_opairM _ _

noncomputable def field (F : CompleteOrderedFieldM N) : Presentation N (ElemM F) where
  U := F.R
  e := ElemM.val
  inj := fun _ _ h => ElemM.ext h
  rep := by
    intro z
    constructor
    · exact fun h => ⟨⟨z,h⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact x.mem
  add x y := F.add ⬝ₘ opairM x y
  definable := ElemM.defFn2_addF F
  law := fun _ _ => rfl
end Presentation

#print axioms Presentation.prod
end E949.Iso

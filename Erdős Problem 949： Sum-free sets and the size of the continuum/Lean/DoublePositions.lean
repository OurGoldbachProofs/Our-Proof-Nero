import EncColor

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Cohen Erdos1127.Constructible E949.Enc
open scoped FirstOrder
namespace E949.Double
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {size enum : M → M} (hs : DefFn1 M size) (he : DefFn1 M enum)
    {mark : M → M → M} (hm : DefFn2 M mark)

private def rootTest (size enum : M → M) (p i : M) : Prop :=
  i ∈ₘ size (sndM p) ∧ (enum (sndM p) ⬝ₘ i) ∈ₘ fstM p

private def pointTest (size enum : M → M) (mark : M → M → M) (p i : M) : Prop :=
  i ∈ₘ size (sndM p) ∧ (enum (sndM p) ⬝ₘ i) = mark (fstM p) (sndM p)

include hs he in
private theorem rootTest_def : Def2 M (rootTest size enum) := by
  apply curry₂
  have x := defFn1_fstM.comp (defFn1_sndM (M := M))
  exact (comp₂ Def2.mem defFn1_sndM (x.comp hs)).and
    (comp₂ Def2.mem ((x.comp he).comp2 defFn1_sndM defFn2_appM)
      (defFn1_fstM.comp defFn1_fstM))

include hs he hm in
private theorem pointTest_def : Def2 M (pointTest size enum mark) := by
  apply curry₂
  have x := defFn1_fstM.comp (defFn1_sndM (M := M))
  exact (comp₂ Def2.mem defFn1_sndM (x.comp hs)).and
    (((x.comp he).comp2 defFn1_sndM defFn2_appM).eq_fn
      ((defFn1_fstM.comp defFn1_fstM).comp2 x hm))

/-- Positions in the moving root and the position of the distinguished coordinate. -/
def positions (r x : M) :=
  opairM (sepM (omegaM M) (Def1.of_def2_left (opairM r x) (rootTest_def hs he)))
    (sepM (omegaM M) (Def1.of_def2_left (opairM r x) (pointTest_def hs he hm)))

theorem positions_def : DefFn2 M (positions hs he hm) := by
  apply fn₂
  have p := defFn1_fstM.comp2 defFn1_sndM (defFn2_opairM (M := M))
  exact (p.comp (CH.fiber_def (omegaM M) (rootTest_def hs he))).comp2
    (p.comp (CH.fiber_def (omegaM M) (pointTest_def hs he hm))) defFn2_opairM

variable (M) in
def positionPalette := finSubM (omegaM M) ×ₘ finSubM (omegaM M)

variable (M) in
theorem positionPalette_bound : CardLeM (positionPalette M) (omegaM M) := by
  have inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  have small := cardLeM_finSubM inf (cardLeM_of_subM (subM_refl (omegaM M)))
  exact cardLeM_prod inf small small

theorem positions_mem (r : M) {x : M} (hx : size x ∈ₘ omegaM M) :
    positions hs he hm r x ∈ₘ positionPalette M := by
  have fin : IsFiniteM (size x) := ⟨_,hx,cardEqM_refl _⟩
  apply opairM_mem_prodM.mpr
  constructor
  · refine mem_finSubM.mpr ⟨sepM_sub _,isFiniteM_of_subM ?_ fin⟩
    intro i hi
    have e := ((mem_sepM _).mp hi).2.1
    rwa [sndM_opairM] at e
  · refine mem_finSubM.mpr ⟨sepM_sub _,isFiniteM_of_subM ?_ fin⟩
    intro i hi
    have e := ((mem_sepM _).mp hi).2.1
    rwa [sndM_opairM] at e

theorem positions_eq {r s x y : M} (hx : size x ∈ₘ omegaM M)
    (eq : size x = size y) (e : positions hs he hm r x = positions hs he hm s y) :
    ∀ i, i ∈ₘ size x → ((enum x ⬝ₘ i) ∈ₘ r ↔ (enum y ⬝ₘ i) ∈ₘ s) ∧
      ((enum x ⬝ₘ i) = mark r x ↔ (enum y ⬝ₘ i) = mark s y) := by
  intro i hi
  have hω := omegaM_isOrdinal.1 _ hx i hi
  have hj : i ∈ₘ size y := eq ▸ hi
  obtain ⟨a,b⟩ := opairM_inj e
  have a' := congrArg (fun A : M => i ∈ₘ A) a
  have b' := congrArg (fun A : M => i ∈ₘ A) b
  constructor
  · simpa only [mem_sepM,rootTest,fstM_opairM,sndM_opairM,hω,hi,hj,true_and] using Iff.of_eq a'
  · simpa only [mem_sepM,pointTest,fstM_opairM,sndM_opairM,hω,hi,hj,true_and] using Iff.of_eq b'

#print axioms positions_def
#print axioms positions_mem
#print axioms positionPalette_bound
#print axioms positions_eq
end
end E949.Double

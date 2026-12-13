import CHClosure
import CHField

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Iso

variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
variable {X : Type*} [AddCommGroup X] [Module ℚ X]

private theorem vary {f g : N → N → N} (hf : DefFn2 N f) (hg : DefFn2 N g) :
    DefFn2 N (fun a x => g (f a x) x) := by
  have h : Definable N (k := 4) (fun xs =>
      f (xs 0) (xs 1) = xs 3 ∧ g (xs 3) (xs 1) = xs 2) :=
    (Definable.reindex (g := (![0,1,3] : Fin 3 → Fin 4)) hf).and
      (Definable.reindex (g := (![3,1,2] : Fin 3 → Fin 4)) hg)
  exact (Definable.ex h).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨u,hu,he⟩
      change f (xs 0) (xs 1) = u at hu
      change g u (xs 1) = xs 2 at he
      rw [← hu] at he
      exact he
    · intro he
      exact ⟨f (xs 0) (xs 1),rfl,he⟩

private theorem nextDef (U : N) {f : N → N → N} (hf : DefFn2 N f) :
    DefFn1 N (fun a => mkFuncM U (hf.fix_left a)) := by
  have rev : DefFn2 N (fun y x => opairM x y) :=
    Definable.reindex (g := (![1,0,2] : Fin 3 → Fin 3)) defFn2_opairM
  have h := vary hf rev
  have hp : Def2 N (fun a z => ∃ x, x ∈ₘ U ∧ opairM x (f a x) = z) := by
    apply Def2.ex_of_def3
    exact (Def3.of_def1_2 (Def1.mem_const U)).and
      (Definable.reindex (g := (![0,2,1] : Fin 3 → Fin 3)) h)
  apply Def2.iff_of_equiv (R := fun a B => ∀ z, z ∈ₘ B ↔ ∃ x, x ∈ₘ U ∧ opairM x (f a x) = z)
  · intro a B
    constructor
    · intro he
      exact extM fun z => (mem_mkFuncM (hf.fix_left a)).trans (he z).symm
    · rintro rfl z
      exact mem_mkFuncM _
  · exact Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).iff (Def3.of_def2_02 hp))

/-- Iterate the operation on the graph of the entire current map U → U.
Only the interpretation at standard natural numbers is required here. -/
theorem nat_maps (U : N) (e : X → N)
    (rep : ∀ z, z ∈ₘ U ↔ ∃ x, e x = z) (add : N → N → N)
    (ha : DefFn2 N add) (law : ∀ x y, add (e x) (e y) = e (x + y)) :
    ∃ t : N → N → N, DefFn2 N t ∧ ∀ (n : ℕ) (x : X), t (natToM N n) (e x) = e (n • x) := by
  have mem : ∀ x, e x ∈ₘ U := fun x => (rep _).mpr ⟨x,rfl⟩
  have h := vary defFn2_appM ha
  obtain ⟨f,_,hz,hs⟩ := omega_rec (mkFuncM U (DefFn1.const (e 0))) (nextDef U h)
  refine ⟨fun n x => (f ⬝ₘ n) ⬝ₘ x,
    vary (Def3.of_def2_02 (DefFn2.fix_left defFn2_appM f)) defFn2_appM,?_⟩
  dsimp only
  intro n
  induction n with
  | zero =>
    intro x
    rw [natToM,hz,zero_smul]
    exact appM_mkFuncM (DefFn1.const (e 0)) (fun _ _ => mem 0) (mem x)
  | succ n ih =>
    intro x
    have into : ∀ y : N, y ∈ₘ U → add ((f ⬝ₘ natToM N n) ⬝ₘ y) y ∈ₘ U := by
      intro y hy
      obtain ⟨w,rfl⟩ := (rep y).mp hy
      rw [ih w,law]
      exact mem _
    rw [natToM,hs _ (natToM_mem_omegaM n),appM_mkFuncM _ into (mem x)]
    change add ((f ⬝ₘ natToM N n) ⬝ₘ e x) (e x) = _
    rw [ih x,law,succ_nsmul]

#print axioms nat_maps
end E949.Iso

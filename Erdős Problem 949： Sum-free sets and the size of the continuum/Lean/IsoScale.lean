import IsoNat
import IsoLine
import IsoRat

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Iso

variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
variable {X : Type*} [AddCommGroup X] [Module ℚ X]

/-- Definability and internal countability of rational lines in an
ω-standard model. The code for a vector need only respect addition. -/
theorem scale_relation (U : N) (e : X → N) (inj : Function.Injective e)
    (rep : ∀ z, z ∈ₘ U ↔ ∃ x, e x = z) (add : N → N → N)
    (ha : DefFn2 N add) (law : ∀ x y, add (e x) (e y) = e (x + y))
    (std : ∀ n : N, n ∈ₘ omegaM N → ∃ k : ℕ, natToM N k = n) :
    ∃ Q : N → N → Prop, Def2 N Q ∧ (∀ x y : X, Q (e x) (e y) ↔ ∃ r : ℚ, y = r • x) ∧
      ∀ x : X, ∃ B : N, CardLeM B (omegaM N) ∧ ∀ r : ℚ, e (r • x) ∈ₘ B := by
  obtain ⟨t,ht,eval⟩ := nat_maps U e rep add ha law
  have mem : ∀ x, e x ∈ₘ U := fun x => (rep _).mpr ⟨x,rfl⟩
  have succ : ∀ (n : ℕ) (y : X), t (succOrdM (natToM N n)) (e y) = e ((n+1) • y) :=
    fun n y => eval (n+1) y
  have signs : ∀ (x : X) (z : N), signed U (e 0) add t (e x) z ↔
      ∃ m : ℕ, e (m • x) = z ∨ e (m • (-x)) = z := by
    intro x z
    constructor
    · rintro (⟨m,hm,eq⟩ | ⟨u,hu,neg,m,hm,eq⟩)
      · obtain ⟨k,rfl⟩ := std m hm
        exact ⟨k, Or.inl ((eval k x).symm.trans eq)⟩
      · obtain ⟨w,rfl⟩ := (rep u).mp hu
        obtain ⟨k,rfl⟩ := std m hm
        rw [law] at neg
        have he : -x = w := neg_eq_of_add_eq_zero_right (inj neg)
        exact ⟨k, Or.inr (by rw [he, ← eval]; exact eq)⟩
    · rintro ⟨m,h|h⟩
      · exact Or.inl ⟨natToM N m,natToM_mem_omegaM m,(eval m x).trans h⟩
      · exact Or.inr ⟨e (-x),mem _,by rw [law,add_neg_cancel],
          natToM N m,natToM_mem_omegaM m,(eval m (-x)).trans h⟩
  let Q := fun x y => ∃ z : N, signed U (e 0) add t x z ∧
    ∃ n, n ∈ₘ omegaM N ∧ t (succOrdM n) y = z
  have correct : ∀ x y : X, Q (e x) (e y) ↔ ∃ r : ℚ, y = r • x := by
    intro x y
    rw [rational_line_iff]
    constructor
    · rintro ⟨z,hz,n,hn,eq⟩
      obtain ⟨k,rfl⟩ := std n hn
      rw [succ] at eq
      obtain ⟨m,h⟩ := (signs x z).mp hz
      exact ⟨k,m,h.imp (fun h' => inj (eq.trans h'.symm)) (fun h' => inj (eq.trans h'.symm))⟩
    · rintro ⟨n,m,h⟩
      refine ⟨e ((n+1) • y),(signs x _).mpr ⟨m,?_⟩,natToM N n,natToM_mem_omegaM n,succ n y⟩
      exact h.imp (fun h' => congrArg e h'.symm) (fun h' => congrArg e h'.symm)
  refine ⟨Q,line_def U (e 0) ha ht,correct,?_⟩
  intro x
  let multiples := fun a : X => imageM (omegaM N) (ht.fix_right (e a))
  have cnt : ∀ a, CardLeM (multiples a) (omegaM N) :=
    fun a => CHClosure.countable_image (ht.fix_right (e a)) (cardLeM_refl _)
  have pos : ∀ (a : X) (m : ℕ), e (m • a) ∈ₘ multiples a :=
    fun a m => (mem_imageM _).mpr ⟨natToM N m,natToM_mem_omegaM m,eval m a⟩
  have small := cardLeM_union ⟨omegaM_isCardinal,subM_refl _⟩ (cnt x) (cnt (-x))
  obtain ⟨B,cB,pre⟩ := countable_preimages (U := U) (succ_def ht) small (by
    intro n hn a ha' b hb' eq
    obtain ⟨k,rfl⟩ := std n hn
    obtain ⟨u,rfl⟩ := (rep a).mp ha'
    obtain ⟨v,rfl⟩ := (rep b).mp hb'
    change t (succOrdM (natToM N k)) (e u) = t (succOrdM (natToM N k)) (e v) at eq
    rw [succ,succ] at eq
    exact congrArg e (multiple_inj k (inj eq)))
  refine ⟨B,cB,?_⟩
  intro r
  obtain ⟨z,hz,n,hn,eq⟩ := (correct x (r • x)).mpr ⟨r,rfl⟩
  apply pre _ (mem _) n hn
  change t (succOrdM n) (e (r • x)) ∈ₘ _
  rw [eq]
  obtain ⟨m,h|h⟩ := (signs x z).mp hz
  · exact mem_unionM.mpr (Or.inl (h ▸ pos x m))
  · exact mem_unionM.mpr (Or.inr (h ▸ pos (-x) m))

#print axioms scale_relation
end E949.Iso

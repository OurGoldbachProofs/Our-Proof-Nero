import CHClosure
import CHField
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Iso

variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
variable {X : Type*} [AddCommGroup X] [Module ℚ X]

/-- The range of a uniformly definable family of countably many maps. -/
private theorem range_def {t : N → N → N} (ht : DefFn2 N t) :
    Def2 N (fun x y => ∃ n, n ∈ₘ omegaM N ∧ t n x = y) := by
  apply Def2.ex_of_def3
  exact (Def3.of_def1_2 (Def1.mem_const (omegaM N))).and
    (Definable.reindex (g := (![2,0,1] : Fin 3 → Fin 3)) ht)

theorem succ_def {t : N → N → N} (ht : DefFn2 N t) :
    DefFn2 N (fun n x => t (succOrdM n) x) := by
  have rev : DefFn2 N (fun x n => t n x) :=
    Definable.reindex (g := (![1,0,2] : Fin 3 → Fin 3)) ht
  exact Definable.reindex (g := (![1,0,2] : Fin 3 → Fin 3))
    (CHDef.preRight rev defFn1_succOrdM)

/-- Pull a countable set back under a countably indexed family of
injections. Both the indexing and the resulting set are internal. -/
theorem countable_preimages {U A : N} {t : N → N → N}
    (ht : DefFn2 N t) (small : CardLeM A (omegaM N))
    (inj : ∀ n, n ∈ₘ omegaM N → ∀ x, x ∈ₘ U → ∀ y, y ∈ₘ U → t n x = t n y → x = y) :
    ∃ B : N, CardLeM B (omegaM N) ∧
      ∀ y, y ∈ₘ U → ∀ n, n ∈ₘ omegaM N → t n y ∈ₘ A → y ∈ₘ B := by
  have p := CHDef.pull2 ht (Def1.mem_const A)
  have sec := CHClosure.section_def p U
  refine ⟨sUnionM (imageM (omegaM N) sec),?_,?_⟩
  · have inf : IsInfCardinalM (omegaM N) := ⟨omegaM_isCardinal,subM_refl _⟩
    apply cardLeM_sUnion inf (CHClosure.countable_image sec (cardLeM_refl _))
    intro C hc
    obtain ⟨n,hn,rfl⟩ := (mem_imageM sec).mp hc
    let D := sepM U (Def1.of_def2_left n p)
    have spec : ∀ x, x ∈ₘ D ↔ x ∈ₘ U ∧ t n x ∈ₘ A :=
      fun x => mem_sepM (Def1.of_def2_left n p)
    have into : ∀ x, x ∈ₘ D → t n x ∈ₘ A := fun x hx => ((spec x).mp hx).2
    have f := ht.fix_left n
    refine cardLeM_trans ⟨mkFuncM D f,isFuncM_mkFuncM f into,?_⟩ small
    intro x hx y hy h
    rw [appM_mkFuncM f into hx,appM_mkFuncM f into hy] at h
    exact inj n hn x ((spec x).mp hx).1 y ((spec y).mp hy).1 h
  · intro y hy n hn h
    exact mem_sUnionM.mpr ⟨_,(mem_imageM sec).mpr ⟨n,hn,rfl⟩,
      (mem_sepM (Def1.of_def2_left n p)).mpr ⟨hy,h⟩⟩

def signed (U zero : N) (add t : N → N → N) (x y : N) : Prop :=
  (∃ m, m ∈ₘ omegaM N ∧ t m x = y) ∨
  (∃ u, u ∈ₘ U ∧ add x u = zero ∧ ∃ m, m ∈ₘ omegaM N ∧ t m u = y)

theorem signed_def (U zero : N) {add t : N → N → N}
    (ha : DefFn2 N add) (ht : DefFn2 N t) :
    Def2 N (signed U zero add t) := by
  exact (range_def ht).or (Def2.ex_of_def3
    ((Def3.of_def1_2 (Def1.mem_const U)).and
    ((Def3.of_def2_02 (CHDef.pull2 ha (Def1.eq_const zero))).and
      (Def3.of_def2_12 (range_def ht).swap))))

theorem line_def (U zero : N) {add t : N → N → N}
    (ha : DefFn2 N add) (ht : DefFn2 N t) :
    Def2 N (fun x y => ∃ z : N, signed U zero add t x z ∧
      ∃ n, n ∈ₘ omegaM N ∧ t (succOrdM n) y = z) :=
  Def2.ex_of_def3 ((Def3.of_def2_02 (signed_def U zero ha ht)).and
    (Def3.of_def2_12 (range_def (succ_def ht))))

#print axioms countable_preimages
#print axioms line_def
end E949.Iso

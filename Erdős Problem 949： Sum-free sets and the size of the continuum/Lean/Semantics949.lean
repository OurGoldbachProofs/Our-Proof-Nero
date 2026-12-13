import Sentence949
import Erdos1127.Internal.Reals
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

def avoidsM (add A S : N) : Prop :=
  ∀ x : N, x ∈ₘ A → ∀ y : N, y ∈ₘ A → ∀ z : N, z ∈ₘ S →
    ¬ opairM (opairM x y) z ∈ₘ add

def questionM (R add : N) : Prop :=
  ∀ S : N, ((∀ x : N, x ∈ₘ S → x ∈ₘ R) ∧ avoidsM add S S) →
    ∃ A : N, (((∀ x : N, x ∈ₘ A → x ∈ₘ R) ∧ CardEqM A R) ∧
      (∀ x : N, x ∈ₘ A → ¬ x ∈ₘ S)) ∧ avoidsM add A S

theorem problem_iff {n : ℕ} (R add : Fin n) (v : Empty → N) (xs : Fin n → N) :
    (problemF R add).Realize v xs ↔ questionM (xs R) (xs add) := by
  simp only [problemF,goodSetF,avoidSumF,questionM,avoidsM,subF,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,BoundedFormula.realize_not,realize_ballF,
    realize_memF,realize_cardEqF_iff,realize_binOpAppF_M,z0,z1,z2,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem models949 : (N ⊨ sentence949) ↔
    ∀ F : CompleteOrderedFieldM N, questionM F.R F.add := by
  simp only [sentence949, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_isCompleteOrderedFieldF_M, problem_iff,
    z0,z1,z2,z3,z4,z5,Fin.snoc_last,Fin.snoc_castSucc]
  constructor
  · intro h F
    exact h F.R F.add F.mul F.le F.zero F.one ⟨F,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro h R add mul le zero one ⟨⟨F,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    exact h F
#print axioms models949
end E949

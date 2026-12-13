import Erdos1127.Syntax
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC
open scoped FirstOrder
namespace E949

/-- No two members of A have their sum in S, allowing repeated summands. -/
def avoidSumF {n : ℕ} (add A S : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ballF A (ballF A.castSucc (ballF S.castSucc.castSucc
    (∼ (binOpAppF add.castSucc.castSucc.castSucc z2 z1 z0))))

def goodSetF {n : ℕ} (R add S A : Fin n) : L_ZFC.BoundedFormula Empty n :=
  subF A R ⊓ cardEqF A R ⊓ ballF A (∼ (memF z0 S.castSucc)) ⊓ avoidSumF add A S

def problemF {n : ℕ} (R add : Fin n) : L_ZFC.BoundedFormula Empty n :=
  ∀' ((subF z0 R.castSucc ⊓ avoidSumF add.castSucc z0 z0) ⟹
    ∃' (goodSetF R.castSucc.castSucc add.castSucc.castSucc z1 z0))

def sentence949 : L_ZFC.Sentence :=
  ∀' (∀' (∀' (∀' (∀' (∀' (isCompleteOrderedFieldF z5 z4 z3 z2 z1 z0 ⟹
    problemF z5 z4))))))

def Independence949 : Prop :=
  Consistent ZFC → Consistent (insert sentence949 ZFC) ∧
    Consistent (insert sentence949.not ZFC)

theorem realize_avoid {M : Type*} [L_ZFC.Structure M] {n : ℕ}
    (add A S : Fin n) (xs : Fin n → M) (v : Empty → M) :
    (avoidSumF add A S).Realize v xs ↔
      ∀ x : M, L_ZFC.Mem x (xs A) → ∀ y : M, L_ZFC.Mem y (xs A) →
        ∀ z : M, L_ZFC.Mem z (xs S) →
          ¬ (binOpAppF add.castSucc.castSucc.castSucc z2 z1 z0).Realize v
            (Fin.snoc (Fin.snoc (Fin.snoc xs x) y) z) := by
  simp [avoidSumF]

#print axioms realize_avoid
end E949



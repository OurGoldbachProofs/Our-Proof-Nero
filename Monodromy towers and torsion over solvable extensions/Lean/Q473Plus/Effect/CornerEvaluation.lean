import Mathlib

/-! Maps on eR and fR are written on the ambient ring by precomposing
with the respective projection. -/
namespace Q473Plus.Effect.CornerEvaluation

variable {R : Type*} [Ring R]

theorem evaluate (e f : R) (T : R → R)
    (right : ∀ a b, T (a * b) = T a * b)
    (source : ∀ a, T (e * a) = T a)
    (target : ∀ a, f * T a = T a) :
    (∀ a, T a = T e * a) ∧ f * T e * e = T e := by
  have he (a : R) : T a = T e * a := (source a).symm.trans (right e a)
  exact ⟨he, by rw [target]; exact (he e).symm⟩

theorem corner_pair (e f : R) (T S : R → R)
    (tr : ∀ a b, T (a * b) = T a * b)
    (ts : ∀ a, T (e * a) = T a) (tt : ∀ a, f * T a = T a)
    (sr : ∀ a b, S (a * b) = S a * b)
    (ss : ∀ a, S (f * a) = S a) (st : ∀ a, e * S a = S a)
    (n : ℤ) (h₁ : S (T e) = n • e) (h₂ : T (S f) = n • f) :
    ∃ x y : R, f * x * e = x ∧ e * y * f = y ∧
      y * x = n.natAbs • e ∧ x * y = n.natAbs • f := by
  obtain ⟨ht, hx⟩ := evaluate e f T tr ts tt
  obtain ⟨hs, hy⟩ := evaluate f e S sr ss st
  refine ⟨T e, n.sign • S f, hx, ?_, ?_, ?_⟩
  · rw [mul_smul_comm, smul_mul_assoc, hy]
  · rw [smul_mul_assoc, ← hs, h₁, ← mul_smul, Int.sign_mul_self, natCast_zsmul]
  · rw [mul_smul_comm, ← ht, h₂, ← mul_smul, Int.sign_mul_self, natCast_zsmul]

/-- The integral identities imply surjectivity and the degree estimate
on geometric points, using divisibility and the torsion cardinality. -/
theorem kernel_bound {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (x : X →+ Y) (y : Y →+ X) (a g : ℕ)
    (left : ∀ P, y (x P) = a • P) (right : ∀ Q, x (y Q) = a • Q)
    (divisible : Function.Surjective (fun Q : Y => a • Q))
    [Finite {P : X // a • P = 0}]
    (torsion : Nat.card {P : X // a • P = 0} = a ^ (2 * g)) :
    Function.Surjective x ∧ Nat.card x.ker ≤ a ^ (2 * g) := by
  constructor
  · intro Q
    obtain ⟨R, hR⟩ := divisible Q
    exact ⟨y R, (right R).trans hR⟩
  · let f : x.ker → {P : X // a • P = 0} := fun P =>
      ⟨P.val, by rw [← left, show x P.val = 0 from P.property, map_zero]⟩
    rw [← torsion]
    exact Nat.card_le_card_of_injective f (fun _ _ h =>
      Subtype.ext (congrArg (fun z : {P : X // a • P = 0} => z.val) h))

end Q473Plus.Effect.CornerEvaluation

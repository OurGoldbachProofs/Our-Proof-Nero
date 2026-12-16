import Mathlib

namespace Q484.CompareFull
open MvPolynomial

variable {L E K Vars I Places : Type} [Field L] [Field E] [Field K] [Algebra L K]
    {Kv : Places → Type} [∀ v, Field (Kv v)]
    (ι : L →+* E) (Γ : Vars → E)
    (origin : I → L) (tensor : I → MvPolynomial Vars L)

/-- The polynomial evaluation square commutes at each compatible place. -/
theorem receivePointMap (embed : ∀ v, K →+* Kv v) (ρ : ∀ v, E →+* Kv v)
    (hcompat : ∀ v x, ρ v (ι x) = embed v (algebraMap L K x))
    (v : Places) (f : MvPolynomial Vars L) :
    eval (fun a => ρ v (Γ a)) (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap L K) f)) =
      ρ v (eval Γ (MvPolynomial.map ι f)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [map_C, eval_C, hcompat]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, map_X, eval_X, hf]

theorem receivePoint
    (hΓ : ∀ j, eval Γ (MvPolynomial.map ι (tensor j)) = ι (origin j))
    (embed : ∀ v, K →+* Kv v) (ρ : ∀ v, E →+* Kv v)
    (hcompat : ∀ v x, ρ v (ι x) = embed v (algebraMap L K x)) :
    ∀ v j, eval (fun a => ρ v (Γ a))
      (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap L K) (tensor j))) =
        embed v (algebraMap L K (origin j)) := by
  intro v j
  rw [receivePointMap ι Γ embed ρ hcompat, hΓ, hcompat]

theorem receivePointEval₂
    (hΓ : ∀ j, eval₂Hom ι Γ (tensor j) = ι (origin j))
    (embed : ∀ v, K →+* Kv v) (ρ : ∀ v, E →+* Kv v)
    (hcompat : ∀ v x, ρ v (ι x) = embed v (algebraMap L K x)) :
    ∀ v j, eval (fun a => ρ v (Γ a))
      (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap L K) (tensor j))) =
        embed v (algebraMap L K (origin j)) := by
  refine receivePoint ι Γ origin tensor ?_ embed ρ hcompat
  intro j
  rw [← hΓ]
  induction tensor j using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, map_X, eval_X, eval₂Hom_X', hf]

#print axioms receivePoint
#print axioms receivePointEval₂
end Q484.CompareFull

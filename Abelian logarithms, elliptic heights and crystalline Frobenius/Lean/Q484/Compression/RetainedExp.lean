import Q484.Compression.ExpSplit
import Q484.Compression.RetainedRank
import Q484.Compression.RetainedAction

noncomputable section
namespace Q484.Compression
open MvPolynomial
variable {σ : Type*} [Fintype σ] [DecidableEq σ] (full : Finset σ) (m J : ℕ)

theorem retained_coeff_eq (P Q : MvPolynomial σ ℂ)
    (h : ∀ d : σ →₀ ℕ, d.degree < J + full.card*(m-1) → P.coeff d = Q.coeff d) :
    retainedMatrix full m J (polyMul P) = retainedMatrix full m J (polyMul Q) := by
  ext a b
  unfold retainedMatrix boxMatrix
  rw [retained_mul_coeff, retained_mul_coeff]
  simp only [ExponentBox.inclusion_apply]
  by_cases hle : b.val.val ≤ a.val.val
  · simp only [hle, ↓reduceIte]
    apply h
    have he := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add] at he
    exact (Nat.le.intro he).trans_lt a.val.degree_lt
  · simp only [hle, ↓reduceIte]

theorem retained_exp_add (P Q : MvPolynomial σ ℂ)
    (hp : P.coeff 0 = 0) (hq : Q.coeff 0 = 0) :
    let K := J + full.card*(m-1)
    retainedMatrix full m J (polyMul (phaseCoupling K expWeight (P+Q))) =
      retainedMatrix full m J (polyMul (phaseCoupling K expWeight P *
        phaseCoupling K expWeight Q)) :=
  retained_coeff_eq full m J _ _ (phaseCoupling_exp_add_coeff _ P Q hp hq)

end Q484.Compression



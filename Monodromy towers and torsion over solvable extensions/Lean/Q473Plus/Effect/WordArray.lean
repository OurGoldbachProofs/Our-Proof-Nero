import Q473Plus.Effect.ComputedExceptional
namespace Q473Plus.Effect
open MvPolynomial
variable {K : Type} [Field K] [DecidableEq K] {a n : ℕ}

def wordExponent (w : Fin a → Fin n) : Fin n →₀ ℕ :=
  let f := fun j => ∑ i, if w i = j then 1 else 0
  ⟨Finset.univ.filter fun j => f j ≠ 0, f, fun j => by simp⟩

theorem exponent_eq (w : Fin a → Fin n) :
    wordExponent w = ∑ i, Finsupp.single (w i) 1 := by
  ext j
  simp [wordExponent,Finsupp.single_apply]

def wordArray (u : (Fin a → Fin n) → K) : MvPolynomial (Fin n) K :=
  let f := fun s => ∑ w, if wordExponent w = s then u w else 0
  let powers := Finset.univ.image (wordExponent (a := a) (n := n))
  AddMonoidAlgebra.ofCoeff ⟨powers.filter fun s => f s ≠ 0, f, fun s => by
    rw [Finset.mem_filter]
    refine and_iff_right_of_imp fun h => ?_
    by_contra bad
    apply h
    exact Finset.sum_eq_zero fun w hw => ite_eq_right fun e =>
      bad (Finset.mem_image.mpr ⟨w,hw,e⟩)⟩

theorem wordArray_eq (u : (Fin a → Fin n) → K) : wordArray u = wordForm u := by
  ext s
  unfold wordForm
  rw [coeff_sum]
  change (∑ w, if wordExponent w = s then u w else 0) = _
  apply Finset.sum_congr rfl
  intro w _
  rw [exponent_eq,← coeff_monomial,monomial_sum_index]
  rfl
end Q473Plus.Effect

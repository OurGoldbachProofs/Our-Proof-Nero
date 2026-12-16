import Q484.Upper.WeightCard

namespace Q484.Upper

open scoped Classical

/-- The omitted distinguished embedding pays for the extra zero summand.
The padded type is inhabited even when there are no exceptional elements. -/
theorem nodeCard {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsScalarTower ℚ F K]
    (τ : K →ₐ[ℚ] ℂ) (i : F) (hi : τ (algebraMap F K i) = Complex.I)
    (bad : Finset (K ≃ₐ[F] K)) (he : 1 ∉ bad) {N : ℕ}
    (hK : Module.finrank ℚ K ≤ 2 ^ N) :
    Fintype.card (Option (↥bad × Bool)) ≤ 2 ^ N := by
  rw [Fintype.card_option]
  exact (Nat.succ_le_of_lt (weightCard_lt τ i hi bad he)).trans hK

variable {K J E : Type}

noncomputable def nodePoly (p : K → J → E → Polynomial GaussianInt) (ξ : K) :
    Option J → E → Polynomial GaussianInt
  | none => 0
  | some v => p ξ v

@[simp] theorem nodePoly_none (p : K → J → E → Polynomial GaussianInt) (ξ : K) :
    nodePoly p ξ none = 0 := rfl

@[simp] theorem nodePoly_some (p : K → J → E → Polynomial GaussianInt) (ξ : K) (v : J) :
    nodePoly p ξ (some v) = p ξ v := rfl

variable [Fintype J] (p : K → J → E → Polynomial GaussianInt)

@[simp] theorem nodePoly_sum (ξ : K) (j : E) :
    (∑ v, nodePoly p ξ v j) = ∑ v, p ξ v j := by
  simp [Fintype.sum_option]

theorem nodePoly_sum_fun (ξ : K) :
    (fun j => ∑ v, nodePoly p ξ v j) = (fun j => ∑ v, p ξ v j) :=
  funext (nodePoly_sum p ξ)

theorem nodePoly_natDegree (ξ : K) (j : E) :
    (∑ v, nodePoly p ξ v j).natDegree = (∑ v, p ξ v j).natDegree := by
  rw [nodePoly_sum]

theorem nodePoly_degree {L : ℕ}
    (hp : ∀ ξ j, (∑ v, p ξ v j).natDegree ≤ 2 * L) :
    ∀ ξ j, (∑ v, nodePoly p ξ v j).natDegree ≤ 2 * L := by
  intro ξ j
  rw [nodePoly_sum]
  exact hp ξ j

end Q484.Upper

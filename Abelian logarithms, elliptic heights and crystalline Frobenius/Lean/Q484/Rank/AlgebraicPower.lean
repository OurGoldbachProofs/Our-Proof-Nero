import Q484.Geometry.Statement

namespace Q484.Rank

open scoped Classical CategoryTheory.MonObj

/-- §11. Use Theorem 1.1 on the power, with the product coordinates indexed
by the chosen points and the rational tangent basis. -/
theorem joint_of_allPlaces {ι₁ ρ K E : Type} {p g : ℕ}
    [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Fact p.Prime] [NontriviallyNormedField E] [CharZero E]
    [NormedAlgebra ℚ_[p] E] [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (h : Geometry.allPlacesAbelianLogarithm)
    (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (B : Geometry.AbelianVariety K) (C : B.parameters (Fin g))
    (hc : B.goodParameters C) (log : B.points →+ (Fin g → E))
    (hn : B.normalizedLog p C log) (x : B.points) (hx : B.cyclicDense x)
    (e : ι₁ × ρ ≃ Fin g) (v : ι₁ × ρ → ℚ_[p])
    (hv : ∀ j, log x (e j) = algebraMap ℚ_[p] E (v j)) :
    AlgebraicIndependent ℚ v := by
  obtain ⟨f, hf, hi⟩ := h K p E hd B g C hc
  have he := B.normalizedLog_unique p C f log hf hn
  subst f
  have hq : AlgebraicIndependent ℚ (log x) :=
    (hi x hx).restrictScalars (algebraMap ℚ K).injective
  have hm : log x ∘ e = (IsScalarTower.toAlgHom ℚ ℚ_[p] E) ∘ v := funext hv
  have hj := hq.comp e e.injective
  rw [hm] at hj
  exact AlgebraicIndependent.of_comp (x := v) (IsScalarTower.toAlgHom ℚ ℚ_[p] E) hj

end Q484.Rank


import Q484.Curve.DivisionSplitting
import Q484.Curve.DivisionCenter

namespace Q484.Curve
open scoped TensorProduct Classical

theorem division_wedderburn (F D : Type) [Field F] [CharZero F] [IsAlgClosed F]
    [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D] :
    ∃ (n : ℕ) (σ : Type) (_ : Fintype σ),
      Nonempty ((F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F)) := by
  apply withDivisionCenter D
  intro K hK hc
  let canonical : Algebra ℚ K := inferInstance
  intro hq hd hz hdim hfd ht
  have eq : hq = canonical := Subsingleton.elim _ _
  subst hq
  obtain ⟨n,_,e⟩ := division_splitting F K D
  exact ⟨n,K →ₐ[ℚ] F,inferInstance,e⟩

end Q484.Curve


import Q484.Upper.OrbitFiber

namespace Q484.NodeVary
open Q484.Upper
theorem transport {K Ξ X : Type} [Field K] [Fintype X] [dec : DecidableEq X]
    {m₂ k₁ s : ℕ}
    {Z : Ξ → Matrix X X K} {ψ : K →+* ℂ}
    {encode : Fin s × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ}
    {Y A I : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    {U r₁ : ℕ} {x bound B₁ b₁ α : ℝ}
    (dec' : DecidableEq X)
    (h : @OrbitFiber K Ξ X _ _ dec m₂ k₁ s Z ψ encode Y A I _ _ _ _ _ _
      U r₁ x bound B₁ b₁ α) :
    @OrbitFiber K Ξ X _ _ dec' m₂ k₁ s Z ψ encode Y A I _ _ _ _ _ _
      U r₁ x bound B₁ b₁ α := by
  cases Subsingleton.elim dec dec'
  exact h
end Q484.NodeVary
#print axioms Q484.NodeVary.transport

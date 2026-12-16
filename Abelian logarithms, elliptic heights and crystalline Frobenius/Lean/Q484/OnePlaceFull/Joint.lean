import Q484.OnePlaceFull.Operator
import Q484.ExtensionsFull.Trace
import Q484.ExtensionsFull.SliceReceiver

namespace Q484.OnePlaceFull
open Q484.ExtensionsFull Q484.Tensor Q484.Smooth Q484.Criterion
open scoped NumberField Classical

variable {F X J V : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
  {n : ℕ}

def JointOperators (ops : Fin n × Bool → Matrix X X F)
    (out : Matrix J X F) (input : Matrix X J F) (budget : ℝ) : Prop :=
  ∃ (G : Ideal (𝓞 F)) (W : ℝ), G ≠ ⊥ ∧ 0 ≤ W ∧
    (∀ t i j, IdealClears G (ops t i j)) ∧ (∀ i j, IdealClears G (out i j)) ∧
    (∀ i j, IdealClears G (input i j)) ∧
    (∀ (σ : F →ₐ[ℚ] ℂ) t i j, ‖σ (ops t i j)‖ ≤ W) ∧
    (∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (out i j)‖ ≤ W) ∧
    (∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (input i j)‖ ≤ W) ∧
    normalizedLogNorm (G^(n+2)) / Real.log 2 +
      Real.logb 2 (max 1 ((Fintype.card X : ℝ)^(n+1) * W^2 * W^n)) ≤ budget

def SliceHeight {H m N s : ℕ} (sample : SliceArray H m N s F) (budget : ℝ) : Prop :=
  ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D / Real.log 2 ≤ budget ∧
    (∀ i j, IdealClears D (readMatrix sample (i,j))) ∧
    ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm D / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix sample (i,j))‖) ≤ budget

theorem JointOperators.height {H m N s : ℕ}
    {ops : Fin (m*s) × Bool → Matrix X X F}
    {out : Matrix (sliceEndpoint H m N s) X F} {input : Matrix X (sliceEndpoint H m N s) F}
    {budget : ℝ} (h : JointOperators ops out input budget) :
    SliceHeight (sliceMatrix ops word out input) budget := by
  obtain ⟨G,W,hG,hW,hop,ho,hi,hb,hbo,hbi,hcost⟩ := h
  obtain ⟨hne,hden,hclear,hheight⟩ := operatorHeight ops out input G hG W hW hop ho hi hb hbo hbi
  exact ⟨_,hne,hden.trans hcost,fun _ _ => hclear _ _,fun σ _ _ => (hheight σ _ _).trans hcost⟩

theorem evalHeight {H m N s : ℕ}
    (shift : Fin (m*s) × Bool → Matrix X X (MvPolynomial V F))
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (z : V → F) {budget : ℝ}
    (h : JointOperators (fun t => (shift t).map (MvPolynomial.eval z)) out input budget) :
    SliceHeight ((sliceMatrix shift word (out.map MvPolynomial.C) (input.map MvPolynomial.C)).map
      (MvPolynomial.eval z)) budget := by
  have aux {I J : Type} (P : Matrix I J F) :
      (P.map (MvPolynomial.C : F →+* MvPolynomial V F)).map (MvPolynomial.eval z) = P := by
    ext i j : 1
    simp
  rw [sliceMatrix_map,aux,aux]
  exact h.height

#print axioms evalHeight
end Q484.OnePlaceFull



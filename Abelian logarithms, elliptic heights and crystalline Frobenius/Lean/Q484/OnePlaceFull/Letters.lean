import Q484.OnePlaceFull.StationJoint
import Q484.OnePlaceFull.StationDegree
import Q484.OnePlaceFull.StationEval

namespace Q484.OnePlaceFull
open Q484.Smooth MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {F X J Ξ V K : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
  [NormedField K] [IsUltrametricDist K] {n : ℕ}

def JointLetters (letters : Ξ → Matrix X X F) (indices : Finset ℕ)
    (coeff : Fin n × Bool → ℕ → F) (digits : Fin n × Bool → ℕ → List Ξ)
    (corr : Fin n × Bool → Matrix X X F) (out : Matrix J X F) (input : Matrix X J F)
    (L : ℕ) (budget : ℝ) : Prop :=
    ∃ (G : Ideal (𝓞 F)) (H : ℝ), G ≠ ⊥ ∧ 1 ≤ H ∧
      (∀ l i j, IdealClears G (letters l i j)) ∧
      (∀ t j, j ∈ indices → IdealClears G (coeff t j)) ∧
      (∀ t i j, IdealClears G (corr t i j)) ∧
      (∀ i j, IdealClears G (out i j)) ∧
      (∀ i j, IdealClears G (input i j)) ∧
      (∀ (σ : F →ₐ[ℚ] ℂ) l i j, ‖σ (letters l i j)‖ ≤ H) ∧
      (∀ (σ : F →ₐ[ℚ] ℂ) t j, j ∈ indices → ‖σ (coeff t j)‖ ≤ H) ∧
      (∀ (σ : F →ₐ[ℚ] ℂ) t i j, ‖σ (corr t i j)‖ ≤ H) ∧
      (∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (out i j)‖ ≤ H) ∧
      (∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (input i j)‖ ≤ H) ∧
      let W := (indices.card : ℝ) * (H * (((Fintype.card X : ℝ) + 1)^L * H^L)) + H
      normalizedLogNorm ((G^(L+1))^(n+2)) / Real.log 2 +
        Real.logb 2 (max 1 ((Fintype.card X : ℝ)^(n+1) * W^2 * W^n)) ≤ budget

theorem JointLetters.operators {letters : Ξ → Matrix X X F} {indices : Finset ℕ}
    {coeff : Fin n × Bool → ℕ → F} {digits : Fin n × Bool → ℕ → List Ξ}
    {corr : Fin n × Bool → Matrix X X F} {out : Matrix J X F} {input : Matrix X J F}
    {L : ℕ} {budget : ℝ}
    (h : JointLetters letters indices coeff digits corr out input L budget)
    (hlen : ∀ t j, j ∈ indices → (digits t j).length ≤ L) :
    JointOperators ((fun t => ∑ j ∈ indices, coeff t j • ((digits t j).map letters).prod) + corr)
      out input budget := by
  obtain ⟨G,H,hG,hH,dl,dw,dc,do₀,di,bl,bw,bc,bo,bi,hcost⟩ := h
  obtain ⟨D,W,hD,hW,dop,dout,din,bop,bout,bin,cost⟩ :=
    stationJoint letters indices coeff digits corr out input G hG L H hH hlen
      dl dw dc do₀ di bl bw bc bo bi
  exact ⟨D,W,hD,hW,dop,dout,din,bop,bout,bin,cost.trans hcost⟩

theorem stationFromLetters {d : ℕ} {budget sampleBudget : ℝ} {I : Type}
    (embed : F →+* K) (x : V → K)
    (letters : Ξ → Matrix X X F) (poly : Ξ → Matrix X X (MvPolynomial V F))
    (indices : Finset ℕ) (coeff : Fin n × Bool → ℕ → F) (digits : Fin n × Bool → ℕ → List Ξ)
    (corr : Fin n × Bool → Matrix X X F) (out : Matrix J X F) (input : Matrix X J F)
    (z : I → V → F) (L : ℕ) (H δ : ℝ)
    (hH : 1 ≤ H) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hlen : ∀ t k, k ∈ indices → (digits t k).length ≤ L)
    (hw : ∀ t k, k ∈ indices → ‖embed (coeff t k)‖ ≤ H)
    (hc : ∀ t i j, ‖embed (corr t i j)‖ ≤ H)
    (hZ : ∀ l i j, ‖embed (letters l i j)‖ ≤ H)
    (he : ∀ l i j, ‖embed (letters l i j) - eval x (MvPolynomial.map embed (poly l i j))‖ ≤ δ)
    (hdeg : ∀ l i j, (poly l i j).totalDegree ≤ d)
    (hOrig : JointLetters letters indices coeff digits corr out input L budget)
    (hSample : ∀ a, JointLetters (fun l => (poly l).map (eval (z a)))
      indices coeff digits corr out input L sampleBudget) :
    let ops := (fun t => ∑ j ∈ indices, coeff t j • ((digits t j).map letters).prod) + corr
    let shift := stationPoly indices coeff digits corr poly
    JointOperators ops out input budget ∧
      (∀ a, JointOperators (fun t => (shift t).map (eval (z a))) out input sampleBudget) ∧
      (∀ a i j, (shift a i j).totalDegree ≤ L*d) ∧
      (∀ a i j, ‖embed (ops a i j)‖ ≤ max (H*H^L) H) ∧
      ∀ a i j, ‖embed (ops a i j) - eval x (MvPolynomial.map embed (shift a i j))‖ ≤
        H*(δ*H^L) := by
  intro ops shift
  refine ⟨hOrig.operators hlen,?_,stationPoly_degree indices coeff digits corr poly hdeg hlen,
    stationEval embed x letters poly indices coeff digits corr L H δ hH hd hd1 hlen hw hc hZ he⟩
  intro a
  have h : (fun t => (shift t).map (eval (z a))) =
      (fun t => ∑ j ∈ indices, coeff t j •
        ((digits t j).map (fun l => (poly l).map (eval (z a)))).prod) + corr :=
    funext (stationPoly_eval indices coeff digits corr poly (z a))
  rw [h]
  exact (hSample a).operators hlen

#print axioms stationFromLetters
end Q484.OnePlaceFull


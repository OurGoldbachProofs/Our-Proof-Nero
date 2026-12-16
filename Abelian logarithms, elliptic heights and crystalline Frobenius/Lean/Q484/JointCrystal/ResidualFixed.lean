import Q484.JointCrystal.ResidualEntry
import Q484.JointCrystal.ResidualLift
import Q484.Quant.LocalStationResidual
import Q484.Criterion.JetCoefficients

namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral Q484.Quant
open NumberField MvPolynomial
open scoped NumberField Classical

set_option maxHeartbeats 1800000 in
/-- The endpoint and its replacement are fixed before the receiving
identity is tested. All powers use the same integral interpolation grid. -/
theorem fixed_endpoint_residues {F I J V ι κ E : Type} [NormedField E] [CharZero E]
    [Fintype (Col ι κ)] [DecidableEq (Col ι κ)] {N : ℕ}
    (f : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex ι κ → E) (Bₚ : Matrix (Fin 2) (Fin 2) E)
    (c₀ d₀ : Cross ι κ E) (a₀ : Node ι κ N) [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype V] [DecidableEq V]
    (s : Finset (Ideal (𝓞 F))) (R : Ideal (𝓞 F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (τ : ∀ v, K v →+* E) (hτ : ∀ v z, ‖τ v z‖ = ‖z‖)
    (hultra : ∀ x y : E, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (t d : ℕ) (endpoint : Matrix I J F)
    (term : Ideal (𝓞 F) → Matrix I J (MvPolynomial V F))
    (x : ∀ v, V → K v) (B P : ℝ) (hb : 1 ≤ B) (hP : 0 ≤ P)
    (deg : ∀ v i j, (MvPolynomial.map (σ v) (term v.val i j)).totalDegree ≤ d)
    (hsize : ∀ v i j, ‖σ v (endpoint i j)‖ ≤ B)
    (entries : ∀ v i j, ∃ a b : (Fin (2 * degreeBound f) → Col ι κ) → E,
      τ v (σ v (endpoint i j)) =
        ∑ w, a w * pureCoordinates (2 * degreeBound f) (jetDirection ι κ E) w ∧
      τ v (eval (x v) (MvPolynomial.map (σ v) (term v.val i j))) =
        ∑ w, b w * receivingJet f mp Bₚ c₀ d₀ a₀ w ∧
      ∀ w, ‖a w - b w‖ ≤ (2 : ℝ)^(-30*P) * B)
    (q : ℕ) (ξ : F) (cost : ↥s → ℝ)
    (hcost : ∀ v, ‖σ v ξ‖ * (B * B ^ t) ≤ (2 : ℝ) ^ cost v)
    (hq : ∀ v, cost v + q ≤ 30 * P)
    (hnorm : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖σ v ((2 : F) ^ q)‖)
    (hs : ∀ v ∈ s, v.IsMaximal)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)
    (hξ : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ s → localMultiple (2 ^ q) (R M : Set F) ξ) :
    let receiving := receivingJet f mp Bₚ c₀ d₀ a₀ =
      pureCoordinates (2 * degreeBound f) (jetDirection ι κ E)
    let L := V → Fin (t*((0+1)*d)+1)
    let A := fun ij : (Fin t → I) × (Fin t → J) => pathTensor endpoint ij.1 ij.2
    let T := fun v (a : L) (ij : (Fin t → I) × (Fin t → J)) =>
      pathTensor ((term v).map (eval (fun u => gridNode F (a u)))) ij.1 ij.2
    ∀ (valid : Ideal (𝓞 F) → L → F → Prop)
      (_ : ∀ v ∈ s, ∀ i, ∀ a : F, ∃ z, z - a ∈ sampleShift q R (T v i) ∧ valid v i z)
      (_ : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ s → ∀ j, A j ∈ R M),
    ∃ lift : Ideal (𝓞 F) → L → F, (∀ v ∈ s, ∀ i, valid v i (lift v i)) ∧
    ∃ r : Residues receiving F ((Fin t → I) × (Fin t → J)) q R,
      r.A = A ∧ r.ξ = ξ ∧ r.s = s ∧
      rawTraceArray r.s r.samples r.ξ r.A r.lift r.T =
        rawTraceArray s (fun _ => Finset.univ) ξ A lift T := by
  intro receiving L A T valid select hA
  apply liftResidual receiving q ξ s R A T hs loc valid select hξ hA
  intro h
  have hend : ∀ v i j, localPair B ((2 : ℝ)^(-30*P) * B) (σ v (endpoint i j))
      (eval (x v) (MvPolynomial.map (σ v) (term v.val i j))) := by
    intro v i j
    obtain ⟨a,b,ha,hb',he⟩ := entries v i j
    have hδ : (2 : ℝ)^(-30*P) * B ≤ B :=
      mul_le_of_le_one_left (by linarith) (Real.rpow_le_one_of_one_le_of_nonpos
        (by norm_num) (by linarith))
    have close := receiving_entry f mp Bₚ c₀ d₀ a₀ h (τ v) (hτ v) hultra _ _ a b ha hb'
      _ (by positivity) he
    refine ⟨hsize v i j, ?_, close⟩
    have le := (ultra v (σ v (endpoint i j))
      (-(σ v (endpoint i j) - eval (x v) (MvPolynomial.map (σ v) (term v.val i j))))).trans
      (max_le (hsize v i j) (by rw [norm_neg]; exact close.trans hδ))
    simpa only [← sub_eq_add_neg, sub_sub_cancel] using le
  exact station_endpoint_residual s R K σ hσ ultra hr t d endpoint term x
    (fun _ _ => gridNode F) (fun v _ => gridNode_injective (σ v) _) hb deg hend
    q ξ cost hcost hq hnorm

end Q484.JointCrystal

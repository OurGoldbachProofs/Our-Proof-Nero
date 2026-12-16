import Q484.JointCrystal.ResidualStation
import Q484.JointCrystal.ResidualLift

namespace Q484.JointCrystal
open Q484.Crystal Q484.Quant Q484.Readout NumberField MvPolynomial Q484.Tensor Q484.Criterion Q484.Smooth Q484.Local Q484.Spectral
open scoped NumberField Classical

def liftedSamples {F L J : Type} [Field F] [NumberField F] [Fintype L] [Fintype J]
    (receiving : Prop) (q : ℕ) (ξ : F) (s : Finset (Ideal (𝓞 F)))
    (R : Ideal (𝓞 F) → Subring F) (A : J → F) (T : Ideal (𝓞 F) → L → J → F) : Prop :=
  ∀ (_ : ∀ v ∈ s, v.IsMaximal)
    (_ : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)
    (valid : Ideal (𝓞 F) → L → F → Prop)
    (_ : ∀ v ∈ s, ∀ i, ∀ a : F, ∃ z, z - a ∈ sampleShift q R (T v i) ∧ valid v i z)
    (_ : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ s → localMultiple (2 ^ q) (R M : Set F) ξ)
    (_ : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ s → ∀ j, A j ∈ R M),
  ∃ lift : Ideal (𝓞 F) → L → F, (∀ v ∈ s, ∀ i, valid v i (lift v i)) ∧
  ∃ r : Residues receiving F J q R, r.A = A ∧ r.ξ = ξ ∧ r.s = s ∧
    rawTraceArray r.s r.samples r.ξ r.A r.lift r.T =
      rawTraceArray s (fun _ => Finset.univ) ξ A lift T

theorem liftedSamples_of_weights {F L J : Type} [Field F] [NumberField F] [Fintype L] [Fintype J]
    (receiving : Prop) (q : ℕ) (ξ : F) (s : Finset (Ideal (𝓞 F)))
    (R : Ideal (𝓞 F) → Subring F) (A : J → F) (T : Ideal (𝓞 F) → L → J → F)
    (hw : ∃ weights : Ideal (𝓞 F) → L → F, ∀ v ∈ s, v.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (R v : Set F) (ξ * (A j - ∑ a, weights v a * T v a j))) :
    liftedSamples receiving q ξ s R A T := by
  intro hs loc valid select hξ hA
  exact liftResidual receiving q ξ s R A T hs loc valid select hξ hA (fun _ => hw)

set_option maxHeartbeats 3200000 in
/-- Single-level consequence of the common greedy correction. All samples
in the local congruences evaluate exactly the returned corrected matrix. -/
theorem receiving_station_residues {F I J V ι κ E : Type} [NormedField E] [CharZero E]
    [Fintype (Col ι κ)] [DecidableEq (Col ι κ)] {N : ℕ}
    (f : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex ι κ → E) (Bₚ : Matrix (Fin 2) (Fin 2) E)
    (c₀ d₀ : Cross ι κ E) (a₀ : Node ι κ N) [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] {m₀ s₀ : ℕ} (y : ℝ)
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ v, NormedField (K v)]
    [∀ v, Algebra F (K v)] [∀ v, CharZero (K v)] [∀ v, IsUltrametricDist (K v)]
    (ultra : ∀ v, ∀ a b : K v, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (p : ℕ) (H P : ℝ)
    (Z : (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I F)
    (π : Ideal (𝓞 F) → Equiv.Perm I) (block rawBits rows d : ℕ)
    (A Hbudget : ℝ) (original : ∀ v, waveDomain m₀ s₀ y → Matrix I I (K v))
    (x : ∀ v, V → K v) (m : ℝ) (hm : 0 ≤ m) (small : m ≤ 10 * P)
    (cost : Matrix I I F → Prop)
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I (MvPolynomial V F))
    (hg : gridWaveConclusion y s K p H P Z π block rawBits rows d A Hbudget
      original x m cost raw)
    (bits : ℕ) (u : Fin (m₀*s₀) × Bool → ℕ → ℤ)
    (w : Fin (m₀*s₀) × Bool → ℕ → F) (c : Fin (m₀*s₀) × Bool → Matrix I I F)
    (out : Matrix J I F) (input : Matrix I J F)
    (hw : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k))
    (hc : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (c t i j))
    (ho : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    (hu : ∀ t k, k ∈ waveIndices y → |u t k| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊) :
    let σ := fun v => algebraMap F (K v)
    let shift := fun v t z => waveShear (π v) (raw t z)
    let ops := (fun t => ∑ k ∈ waveIndices y, w t k • Z t (u t k)) + c
    let endpoint := sliceMatrix ops word out input
    let B := ((2 : ℝ) ^ (2*m)) ^ (m₀*s₀ + 2)
    (∀ v, (‖σ v (2 : F)‖⁻¹)^bits ≤ (2 : ℝ)^m) →
    (∀ v (r : waveDomain m₀ s₀ y) i j, ‖σ v (Z r.1.1 r.1.2 i j)‖ ≤ (2 : ℝ)^m) →
    (∀ (τ : ∀ v, K v →+* E) (_ : ∀ v z, ‖τ v z‖ = ‖z‖)
      (_ : ∀ a b : E, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
      (_ : ∀ v (r : waveDomain m₀ s₀ y) i j,
        ∃ a b : (Fin (2 * degreeBound f) → Col ι κ) → E,
          τ v (original v r i j) =
            ∑ w, a w * pureCoordinates (2 * degreeBound f) (jetDirection ι κ E) w ∧
          τ v ((((shift v.val r.1.1 r.1.2).map (MvPolynomial.map (σ v))).map (eval (x v))) i j) =
            ∑ w, b w * receivingJet f mp Bₚ c₀ d₀ a₀ w ∧
          ∀ w, ‖a w - b w‖ ≤ (2 : ℝ)^(-40*P)),
      receivingJet f mp Bₚ c₀ d₀ a₀ =
        pureCoordinates (2 * degreeBound f) (jetDirection ι κ E) →
    (∀ v (r : waveDomain m₀ s₀ y) i j, ‖original v r i j‖ ≤ (2 : ℝ)^m) →
    ∀ (R : Ideal (𝓞 F) → Subring F)
      (_ : ∀ v, DenseRange (σ v))
      (_ : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
      (t : ℕ)
      (grid : Ideal (𝓞 F) → V → Fin (t * ((0+1)*((m₀*s₀+2)*d)) + 1) → F)
      (_ : ∀ v : ↥s, ∀ a, Function.Injective (fun i => σ v (grid v.val a i)))
      (q : ℕ) (ξ : F) (loss : ↥s → ℝ)
      (_ : ∀ v, ‖σ v ξ‖ * (B * B ^ t) ≤ (2 : ℝ) ^ loss v)
      (_ : ∀ v, loss v + q ≤ 30 * P)
      (_ : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖σ v ((2 : F) ^ q)‖),
    ∃ U : Matrix I I F, cost U ∧
    ∃ lift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I F,
      let op : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I (MvPolynomial V F) :=
        fun v t z => shift v t z * (waveShear (π v) U).map C + (lift v t z).map C
      let poly := fun v t =>
        (∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial V F) • op v t (u t k)) + (c t).map C
      let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
      let main := fun ij : (Fin t → (Fin (m₀*s₀) → Bool) × J) × (Fin t → J) =>
        pathTensor endpoint ij.1 ij.2
      let T := fun v (a : V → Fin (t*((0+1)*((m₀*s₀+2)*d))+1))
          (ij : (Fin t → (Fin (m₀*s₀) → Bool) × J) × (Fin t → J)) =>
        pathTensor ((term v).map (eval (fun l => grid v l (a l)))) ij.1 ij.2
      let receiving := receivingJet f mp Bₚ c₀ d₀ a₀ =
        pureCoordinates (2 * degreeBound f) (jetDirection ι κ E)
      liftedSamples receiving q ξ s R main T) := by
  intro σ shift ops endpoint B hbits hz τ hτ hultra entries h horig R dense hr t grid hinj q ξ loss hcost hq hnorm
  obtain ⟨U, hu', lift, hw'⟩ := receiving_station_residual f mp Bₚ c₀ d₀ a₀ y s K ultra p H P Z π
    block rawBits rows d A Hbudget original x m hm small cost raw hg bits u w c out input
    hw hc ho hi hu hbits hz τ hτ hultra entries h horig R dense hr t grid hinj q ξ loss hcost hq hnorm
  refine ⟨U,hu',lift,?_⟩
  intro op poly term main T receiving
  exact liftedSamples_of_weights receiving q ξ s R main T hw'

end Q484.JointCrystal

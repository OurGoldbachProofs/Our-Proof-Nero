import Q484.Smooth.WaveTransfer
import Q484.Smooth.ShiftWordModel
import Q484.Smooth.WordDen

namespace Q484.Criterion
open Q484.Compression Q484.Smooth NumberField

set_option maxHeartbeats 1800000 in
/-- From a common alphabet of shifts to the four simultaneous input
conditions hE, he₀, hden₀ and hall of Tensor.assemble_natural_joint. -/
theorem naturalShift {H m N s : ℕ} [NeZero N] {Y F : Fin m → Type}
    {I K S : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
    (e : I ≃ Fin H × (∀ j, Y j)) (f : ∀ j, Fin N ↪ F j)
    (A : ∀ j, Matrix (Y j) (F j) ℂ) (D : ∀ j, Matrix (F j) (Y j) ℂ)
    (hda : ∀ j, D j * A j = 1) (had : ∀ j, A j * D j = 1)
    (σ : K →ₐ[ℚ] ℂ) (Z : S → Matrix I I K)
    (P L ε : S → Matrix I I ℂ) (w : Fin (m*s) × Bool → ℤ → List S)
    (B δ y ρ err C : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hs : ∀ a, (Z a).map σ = P a + L a + ε a)
    (ha : ∀ a i j, ‖P a i j‖ ≤ B)
    (hb : ∀ a i j, ‖P a i j + ε a i j‖ ≤ B)
    (herr : ∀ a i j, ‖ε a i j‖ ≤ δ)
    (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (hden : ∀ a i j, IdealClears J (Z a i j))
    (hC : 0 ≤ C) (hall : ∀ (τ : K →+* ℂ) a i j, ‖τ (Z a i j)‖ ≤ C)
    (len : ℕ)
    (model : ∀ (t : Fin (m*s) × Bool) (u : ℤ), |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      (w t u).length ≤ len ∧
      (Fintype.card I : ℝ)^(w t u).length * ((w t u).length + 1 : ℕ) *
        B^(w t u).length * δ ≤ err ∧
      ∃ E : ∀ j, Matrix (Y j) (Y j) ℂ,
        (∀ j, j ≠ gridActive t → E j = 1) ∧
        (∀ j, j = gridActive t → ∀ i k : Fin N, (k.val : ℤ) = (i.val : ℤ) - u →
          ∀ z, (E j * (A j).submatrix id (f j)) z i = A j z (f j k)) ∧
        ((H * (∑ j, ((if j = gridActive t then u.natAbs else 0) + (Fintype.card (Y j) - N)) *
          ∏ k ∈ Finset.univ.erase j, Fintype.card (Y k)) +
          (distinguishedLift e (piMatrix E) - ((w t u).map P).prod).rank +
          ((w t u).map fun a => (L a).rank).sum : ℕ) : ℝ) ≤ ρ) :
    let W := fun t u => ((w t u).map Z).prod
    ∃ M : Fin (m*s) × Bool → ℤ → Matrix I I ℂ,
      (∀ (t : Fin (m*s) × Bool) (u : ℤ), |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
        ((distinguishedLift e (piMatrix (waveTerm f A D t u)) - M t u).rank : ℝ) ≤ ρ) ∧
      (∀ (t : Fin (m*s) × Bool) (u : ℤ), |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
        ∀ i j, ‖M t u i j - σ (W t u i j)‖ ≤ err) ∧
      J ^ len ≠ ⊥ ∧
      (∀ (t : Fin (m*s) × Bool) (u : ℤ), |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
        ∀ i j, IdealClears (J ^ len) (W t u i j)) ∧
      (∀ (t : Fin (m*s) × Bool) (u : ℤ), |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
        ∀ (τ : K →+* ℂ) i j, ‖τ (W t u i j)‖ ≤ ((Fintype.card I : ℝ) * C + 1)^len) := by
  classical
  intro W
  have single : ∀ (t : Fin (m*s) × Bool) (u : ℤ), |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∃ M : Matrix I I ℂ,
        ((distinguishedLift e (piMatrix (waveTerm f A D t u)) - M).rank : ℝ) ≤ ρ ∧
        ∀ i j, ‖M i j - σ (W t u i j)‖ ≤ err := by
    intro t u hu
    obtain ⟨_, herror, E, hi, he, hr⟩ := model t u hu
    obtain ⟨M,hM,hz⟩ := shiftWordModel e f A D hda had t u E hi he
      σ.toRingHom Z P L ε (w t u) B δ hB hδ hs ha hb herr _ le_rfl
    exact ⟨M, (Nat.cast_le.mpr hM).trans hr, fun i j => (hz i j).trans herror⟩
  choose M hM using single
  refine ⟨fun t u => if h : |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ then M t u h else 0,
    ?_, ?_, pow_ne_zero len hJ, ?_, ?_⟩
  · intro t u h
    simp only [dite_eq_left h]
    exact (hM t u h).1
  · intro t u h
    simp only [dite_eq_left h]
    exact (hM t u h).2
  · exact fun t u h => wordDen Z hden (w t u) (model t u h).1
  · exact fun t u h τ => wordSize Z τ hC (hall τ) (w t u) (model t u h).1

end Q484.Criterion


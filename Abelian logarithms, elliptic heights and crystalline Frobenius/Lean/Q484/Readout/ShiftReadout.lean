import Q484.Readout.ShiftQ
import Q484.Readout.ShiftCharacter
import Q484.Readout.ShiftInjective
import Q484.Readout.ShiftPerfect
import Q484.Readout.ShiftForms
import Q484.Smooth.GlobalShiftLetter

namespace Q484.Readout
open Q484.Arch Q484.Smooth Matrix
open scoped Fin.CommRing
noncomputable section
set_option maxHeartbeats 2400000

variable {n N d : ℕ} [NeZero N] {G E L : Type} [Group G] [AddCommGroup E]
    [DistribMulAction G E] [Field L]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q) (g : G)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))

theorem shiftReadout (τ : L →+* ℂ) (ζ : L) (hζ : ζ ^ N = 1)
    (hτ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    let X := Multiplicative (FullGrid (Fin n) N)
    let q := fun x : X => (shiftQ h N x).toAdd
    ∃ χ : X → X →* Lˣ, Function.Injective χ ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      Function.Bijective q ∧ (∀ a b, q (a*b) = q a + q b) ∧
      ∀ (hq : Function.Bijective q) (b : Fin d → ℤ) (x : X),
        τ (globalShiftChar χ q hq (fun j => (b j : ZMod N)) x : L) =
          Complex.exp (2 * Real.pi * Complex.I *
            (gridCharacterResidue (shiftMark (shiftBaseMark h) b)
              (shiftFreq (shiftBaseFreq h) b) (fullGridPerm label hi ho Q hf g x.toAdd)).val / N) := by
  intro X q
  obtain ⟨χ, hχ, hc⟩ := shiftCharacter τ ζ hζ hτ (shiftQ h N)
    (shiftResidue label hi ho Q hf g h) (shiftResidue_add_left label hi ho Q hf g h)
    (shiftResidue_add_right label hi ho Q hf g h)
  have hinj := shiftInjective τ (shiftQ h N) (shiftResidue label hi ho Q hf g h)
    (shiftResidue_add_left label hi ho Q hf g h)
    (shiftResidue_perfect_left label hi ho Q hf g h) χ hc
  refine ⟨χ, hinj, hχ, ?_, ?_, ?_⟩
  · exact (Multiplicative.toAdd : Multiplicative (Fin d → ZMod N) ≃ _).bijective.comp
      (shiftQ h N).bijective
  · intro a b
    exact congrArg Multiplicative.toAdd (map_mul (shiftQ h N) a b)
  · intro hq b x
    rw [hc hq, gridCharacterResidue_sum h (fun j => (b j : ZMod N)) _ _
      (by rw [shiftMark_base]) (by intro j i; rw [shiftFreq_base])]
    rfl

theorem shiftLetter_eq (J : ℕ)
    (forms : Fin d → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (δ : Fin d → ℂ) (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    (b : Fin d → ℤ) (ψ : Multiplicative (FullGrid (Fin n) N) → ℂ)
    (hp : ∀ x, ψ x = Complex.exp (2 * Real.pi * Complex.I *
      (gridCharacterResidue (shiftMark (shiftBaseMark h) b) (shiftFreq (shiftBaseFreq h) b)
        (fullGridPerm label hi ho Q hf g x.toAdd)).val / N)) :
    globalShiftLetter J ψ (shiftDirection forms δ i e *ᵥ (fun j => (b j : ℂ))) =
      shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J) 1
        (fun x => stationJetCoeff
          (fun y : FullGrid (Fin n) N => Complex.exp (2 * Real.pi * Complex.I *
            (gridCharacterResidue (shiftMark (shiftBaseMark h) b)
              (shiftFreq (shiftBaseFreq h) b) y).val / N))
          (fun _ => fun j => characterDirection (shiftForms forms b) (shiftDelta δ b)
            i (fun a => e a) (Pi.single j 1)) (fullGridPerm label hi ho Q hf g x)) := by
  rw [shiftDirection_mulVec, funext hp]
  rfl

end
end Q484.Readout

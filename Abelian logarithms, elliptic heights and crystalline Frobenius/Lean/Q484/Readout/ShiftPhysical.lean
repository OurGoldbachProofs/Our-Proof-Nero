import Q484.Readout.ShiftReadout
import Q484.Readout.ShiftBasis
import Q484.Smooth.GlobalShiftIdeal

namespace Q484.Readout
open Q484.Arch Q484.Smooth Matrix
open scoped Fin.CommRing
noncomputable section
set_option maxHeartbeats 2800000

variable {n N d : ℕ} [NeZero N] {G E L V : Type} [Group G] [AddCommGroup E]
    [DistribMulAction G E] [Field L] [AddCommGroup V] [Module ℂ V]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q) (g : G)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)

def physicalJet (b : Fin d → ℤ) :=
  stationJetCoeff (fun y : FullGrid (Fin n) N => Complex.exp (2 * Real.pi * Complex.I *
    (gridCharacterResidue (shiftMark (shiftBaseMark h) b) (shiftFreq (shiftBaseFreq h) b) y).val / N))
    (fun _ => fun j => characterDirection (shiftForms (shiftBasisForm h period t) b)
      (shiftDelta (shiftBasisDelta h period t mark) b) (h.symm (.inl ()))
      (fun a => shiftBlock h a) (Pi.single j 1))

theorem shiftPhysical (τ : L →+* ℂ) (ζ : L) (hζ : ζ ^ N = 1)
    (hτ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    let X := Multiplicative (FullGrid (Fin n) N)
    let q := fun x : X => (shiftQ h N x).toAdd
    ∃ (χ : X → X →* Lˣ) (hq : Function.Bijective q),
      Function.Injective χ ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧ (∀ a b, q (a*b) = q a + q b) ∧
      ∀ {α β : Type} {k : ℕ} (J : ℕ) (e : Fin k ≃ α × β × Fin d)
        (b : Fin k → ℤ) (r : α × β),
        globalShiftIdeal τ J (fun _ => χ) (fun _ => q) (fun _ => hq)
          (fun _ => shiftBasisMatrix h period t mark) e b r =
        shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J) 1
          (fun x => physicalJet (N := N) h period t mark
            (fun j => -b (e.symm (r.1,r.2,j))) (fullGridPerm label hi ho Q hf g x)) := by
  intro X q
  obtain ⟨χ,hinj,hχ,hq,hadd,hp⟩ := shiftReadout label hi ho Q hf g h τ ζ hζ hτ
  refine ⟨χ,hq,hinj,hχ,hadd,?_⟩
  intro α β k J e b r
  let v := fun j => -b (e.symm (r.1,r.2,j))
  have hx := shiftLetter_eq label hi ho Q hf g h J (shiftBasisForm h period t)
    (shiftBasisDelta h period t mark) (h.symm (.inl ())) (shiftBlock h) v _ (hp hq v)
  simpa only [globalShiftIdeal, shiftBasisMatrix, physicalJet, v, Int.cast_neg] using hx

end
end Q484.Readout

import Q484.Readout.ShiftPhysical
import Q484.Readout.ShiftFixed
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
    (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)

theorem shiftFixedPhysical (τ₀ : L →+* ℂ) (ζ : L) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    let X := Multiplicative (FullGrid (Fin n) N)
    ∃ χ : X → X →* Lˣ, Function.Injective χ ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      ∀ (τ : L →+* ℂ) (g : G) (κ : (ZMod N)ˣ),
      τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val →
      let q := dualGrid label hi ho Q hf g h κ
      ∀ (hq : Function.Bijective q),
      ∀ {α β : Type} {k : ℕ} (J : ℕ) (e : Fin k ≃ α × β × Fin d)
        (b : Fin k → ℤ) (r : α × β),
        globalShiftIdeal τ J (fun _ => χ) (fun _ => q) (fun _ => hq)
          (fun _ => shiftBasisMatrix h period t mark) e b r =
        shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J) 1
          (fun x => physicalJet (N := N) h period t mark
            (fun j => -b (e.symm (r.1,r.2,j))) (fullGridPerm label hi ho Q hf g x)) := by
  intro X
  obtain ⟨χ,hinj,hχ,hp⟩ := shiftFixed label hi ho Q hf h τ₀ ζ hζ h₀
  refine ⟨χ,hinj,hχ,?_⟩
  intro τ g κ hτ q hq α β k J e b r
  let v := fun j => -b (e.symm (r.1,r.2,j))
  have hx := shiftLetter_eq label hi ho Q hf g h J (shiftBasisForm h period t)
    (shiftBasisDelta h period t mark) (h.symm (.inl ())) (shiftBlock h) v _ (hp τ g κ hτ hq v)
  simpa only [globalShiftIdeal, shiftBasisMatrix, physicalJet, v, Int.cast_neg] using hx

end
end Q484.Readout


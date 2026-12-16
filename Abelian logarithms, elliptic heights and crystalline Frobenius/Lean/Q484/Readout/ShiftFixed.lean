import Q484.Readout.ShiftDualGrid
import Q484.Readout.ShiftTwist
import Q484.Readout.ShiftReadout

namespace Q484.Readout
open Q484.Smooth
open scoped Fin.CommRing
noncomputable section
set_option maxHeartbeats 2400000

variable {n N d : ℕ} [NeZero N] {G E L : Type} [Group G] [AddCommGroup E]
    [DistribMulAction G E] [Field L]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))

theorem shiftFixed (τ₀ : L →+* ℂ) (ζ : L) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    let X := Multiplicative (FullGrid (Fin n) N)
    ∃ χ : X → X →* Lˣ, Function.Injective χ ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      ∀ (τ : L →+* ℂ) (g : G) (κ : (ZMod N)ˣ),
        τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val →
        let q := dualGrid label hi ho Q hf g h κ
        ∀ (hq : Function.Bijective q) (b : Fin d → ℤ) (x : X),
          τ (globalShiftChar χ q hq (fun j => (b j : ZMod N)) x : L) =
            Complex.exp (2 * Real.pi * Complex.I *
              (gridCharacterResidue (shiftMark (shiftBaseMark h) b)
                (shiftFreq (shiftBaseFreq h) b) (fullGridPerm label hi ho Q hf g x.toAdd)).val / N) := by
  intro X
  obtain ⟨χ, hχ, hc⟩ := shiftCharacter τ₀ ζ hζ h₀ (shiftQ h N)
    (shiftResidue label hi ho Q hf 1 h) (shiftResidue_add_left label hi ho Q hf 1 h)
    (shiftResidue_add_right label hi ho Q hf 1 h)
  refine ⟨χ, shiftInjective τ₀ (shiftQ h N) _ (shiftResidue_add_left label hi ho Q hf 1 h)
    (shiftResidue_perfect_left label hi ho Q hf 1 h) χ hc, hχ, ?_⟩
  intro τ g κ hτ q hq b x
  let v := fun j => (b j : ZMod N)
  let y := (Equiv.ofBijective q hq).symm v
  have hy : q y = v := (Equiv.ofBijective q hq).apply_symm_apply v
  let q₀ := fun z : X => (shiftQ h N z).toAdd
  have hb : Function.Bijective q₀ := (shiftQ h N).bijective
  have hx := hc hb (q₀ y) x
  change τ₀ (χ ((Equiv.ofBijective q₀ hb).symm ((Equiv.ofBijective q₀ hb) y)) x : L) = _ at hx
  rw [Equiv.symm_apply_apply] at hx
  simp only [shiftResidue, map_one, Equiv.Perm.one_apply] at hx
  have ht := shiftTwist τ₀ τ ζ h₀ hζ κ hτ (χ y x : L)
    (∑ j, shiftRow h y.toAdd j * shiftRow h x.toAdd j) hx
  rw [← dualGrid_pair label hi ho Q hf g h κ y x.toAdd] at ht
  change τ (χ y x : L) = Complex.exp (2 * Real.pi * Complex.I *
    (shiftResidue label hi ho Q hf g h (q y) x.toAdd).val / N) at ht
  rw [hy] at ht
  rw [gridCharacterResidue_sum h v _ _ (by simp only [shiftMark_base, v])
    (by intro j i; simp only [shiftFreq_base, v])]
  exact ht

end
end Q484.Readout


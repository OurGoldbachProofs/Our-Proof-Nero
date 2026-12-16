import Q484.Readout.ShiftFixedBoth
import Q484.Readout.ShiftStandard
import Q484.General.DualCharacter

namespace Q484.Upper
open Q484.Smooth Q484.FourierCut Q484.Main Q484.Stopping Q484.Readout Q484.General
open scoped Fin.CommRing
set_option maxHeartbeats 2400000
set_option quotPrecheck false
variable {n N : ℕ} [NeZero N] {Γ E K : Type} [Group Γ] [AddCommGroup E]
    [DistribMulAction Γ E] [Field K]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q)
local notation "d" => (Fintype.card (Fin 1 × Letter (Fin n)))
local notation "G" => Multiplicative (FullGrid (Fin n) N)

/-- The distinguished pairing determines the character before pullback. -/
theorem nodeCharacter (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (χ : G → G →* Kˣ)
    (hpair : ∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin d → ℤ) (y : G),
      τ₀ (globalShiftChar χ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N))
    (τ : K →+* ℂ) (g : Γ) (κ : (ZMod N)ˣ) (hκ : τ ζ = ZMod.stdAddChar κ.val)
    (e : G ≃* G)
    (hq : Function.Bijective (dualGrid label hi ho Q hf g (flattenShift n) κ))
    (u : Fin d → ℤ) (y : G) :
    τ (globalShiftChar (dualCharacter χ e) (dualGrid label hi ho Q hf g (flattenShift n) κ)
      hq (fun j => (u j : ZMod N)) y : K) =
      realPhase (Q484.FourierCut.gridPoint (flattenOne n N
        (fullGridPerm label hi ho Q hf g (e.symm y).toAdd))) u := by
  obtain ⟨χ₁, _, _, hmain, hphase⟩ :=
    shiftFixed_flatten_both label hi ho Q hf τ₀ ζ hζ h₀
  have heq : χ = χ₁ := by
    funext a
    apply MonoidHom.ext
    intro x
    apply Units.ext
    apply τ₀.injective
    let q₀ := fun z : G => (shiftQ (flattenShift n) N z).toAdd
    have hb : Function.Bijective q₀ := (shiftQ (flattenShift n) N).bijective
    let b : Fin d → ℤ := fun j => ((q₀ a j).val : ℤ)
    have hcast : (fun j => (b j : ZMod N)) = q₀ a := by
      funext j
      simp [b]
    have hx := (hpair hb b x).trans (hmain hb b x).symm
    rw [hcast] at hx
    change τ₀ (χ ((Equiv.ofBijective q₀ hb).symm ((Equiv.ofBijective q₀ hb) a)) x : K) =
      τ₀ (χ₁ ((Equiv.ofBijective q₀ hb).symm ((Equiv.ofBijective q₀ hb) a)) x : K) at hx
    rwa [Equiv.symm_apply_apply] at hx
  rw [dualCharacter_shift, heq]
  exact hphase τ g κ (hκ.trans (shiftStandard κ.val).symm) hq u (e.symm y)

end Q484.Upper

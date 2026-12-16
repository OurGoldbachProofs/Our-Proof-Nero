import Q484.Upper.NodeCharacter
import Q484.FourierCut.NodeShear

namespace Q484.FourierCut
open Q484.Upper
open Q484.Smooth Q484.FourierCut Q484.Main Q484.Stopping Q484.Readout Q484.General
open scoped Fin.CommRing
set_option maxHeartbeats 2400000
set_option quotPrecheck false
variable {n N : ℕ} [NeZero N] {Γ E K : Type} [Group Γ] [AddCommGroup E]
    [DistribMulAction Γ E] [Field K]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)

local notation "d" => (Fintype.card (Fin 1 × Letter (Fin n)))
local notation "G" => Multiplicative (FullGrid (Fin n) N)

/-- The distinguished pairing determines the character before pullback. -/
theorem nodePhase (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (χ : G → G →* Kˣ)
    (hpair : ∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin d → ℤ) (y : G),
      τ₀ (globalShiftChar χ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N))
    (τ : K →+* ℂ) (g : Γ) (κ : (ZMod N)ˣ) (hκ : τ ζ = ZMod.stdAddChar κ.val)
    (b : Fin n → ZMod N)
    (hq : Function.Bijective (dualGrid (nodeLabel label) (nodeLabel_inj label hi) (nodeLabel_onto label ho)
        (0,1) (nodeFixed E N) (nodeAction label g b) (flattenShift n) κ))
    (u : Fin d → ℤ) (y : G) :
    τ (globalShiftChar (dualCharacter χ (markMulEquiv b)) (dualGrid (nodeLabel label) (nodeLabel_inj label hi) (nodeLabel_onto label ho)
        (0,1) (nodeFixed E N) (nodeAction label g b) (flattenShift n) κ)
      hq (fun j => (u j : ZMod N)) y : K) =
      realPhase (Q484.FourierCut.gridPoint (flattenOne n N
        (fullGridPerm label hi ho 0 (fun _ : Γ => by simp) g y.toAdd))) u := by
  have h := nodeCharacter (nodeLabel label) (nodeLabel_inj label hi) (nodeLabel_onto label ho)
    (0,1) (nodeFixed E N) τ₀ ζ hζ h₀ χ hpair τ (nodeAction label g b) κ hκ
    (markMulEquiv b) hq u y
  rw [node_perm_inv] at h
  exact h

end Q484.FourierCut

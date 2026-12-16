import Q484.MixedFull.CharacterTower

namespace Q484.Mixed
open Q484.Readout Q484.Smooth Q484.Main
variable {F I : Type} [Field F] {N d : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem divisionShiftPhase (τ : F →+* ℂ) (χ : G → G →* Fˣ)
    (index : Fin d ≃ Letter I) (A : (Letter I → ZMod N) ≃ₗ[ZMod N] (Letter I → ZMod N))
    (q : G → Fin d → ZMod N) (hq : Function.Bijective q)
    (hphase : ∀ a (v : Letter I → ZMod N),
      τ (χ a (Multiplicative.ofAdd (v ∘ index)) : F) =
        ZMod.stdAddChar (dotProduct (q a) (A v ∘ index)))
    (u : Fin d → ZMod N) (v : Letter I → ZMod N) :
    τ (globalShiftChar χ q hq u (Multiplicative.ofAdd (v ∘ index)) : F) =
      ZMod.stdAddChar (dotProduct u (A v ∘ index)) := by
  have ha : q ((Equiv.ofBijective q hq).symm u) = u := (Equiv.ofBijective q hq).apply_symm_apply u
  rw [globalShiftChar, hphase, ha]

theorem divisionShiftColumns [Fintype I] [DecidableEq I] {E Γ : Type}
    [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]
    (label : (I → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q) (γ : Γ)
    (τ : F →+* ℂ) (χ : G → G →* Fˣ)
    (index : Fin d ≃ Letter I) (q : G → Fin d → ZMod N) (hq : Function.Bijective q)
    (hphase : ∀ a (v : Letter I → ZMod N),
      τ (χ a (Multiplicative.ofAdd (v ∘ index)) : F) =
        ZMod.stdAddChar (dotProduct (q a) (globalLetter label hi ho Q hf γ v ∘ index)))
    (u : Fin d → ZMod N) (x : ZMod N) (w : I → ZMod N) (S : I → I → ZMod N) :
    τ (globalShiftChar χ q hq u (Multiplicative.ofAdd (ringColumns (x,w,S) ∘ index)) : F) =
      ZMod.stdAddChar (dotProduct u (ringColumns (x,
        torsionAction label hi ho γ w + x • shiftLabel label ho Q hf γ,
        fun j => torsionAction label hi ho γ (S j)) ∘ index)) := by
  rw [divisionShiftPhase τ χ index (globalLetter label hi ho Q hf γ) q hq hphase,
    globalLetter, ringAffineAction_apply]
  rfl

end Q484.Mixed

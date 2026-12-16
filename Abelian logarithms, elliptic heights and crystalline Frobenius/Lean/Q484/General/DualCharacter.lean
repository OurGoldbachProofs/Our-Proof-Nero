import Q484.Smooth.GlobalShiftFourier

namespace Q484.General
open Q484.Smooth

variable {G K : Type*} [Group G] [Field K]

def dualCharacter (χ : G → G →* Kˣ) (e : G ≃* G) (i : G) : G →* Kˣ :=
  (χ i).comp e.symm.toMonoidHom

theorem dualCharacter_spec (χ : G → G →* Kˣ) (e : G ≃* G)
    (hi : Function.Injective χ) (hm : ∀ a b, χ (a * b) = χ a * χ b) :
    Function.Injective (dualCharacter χ e) ∧
      ∀ a b, dualCharacter χ e (a * b) = dualCharacter χ e a * dualCharacter χ e b := by
  constructor
  · intro a b hab
    apply hi
    apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := e.symm.surjective x
    exact DFunLike.congr_fun hab y
  · intro a b
    unfold dualCharacter
    rw [hm]
    rfl

theorem dualCharacter_shift {d N : ℕ} (χ : G → G →* Kˣ) (e : G ≃* G)
    (q : G → Fin d → ZMod N) (hq : Function.Bijective q) (u : Fin d → ZMod N) (y : G) :
    globalShiftChar (dualCharacter χ e) q hq u y = globalShiftChar χ q hq u (e.symm y) := rfl

theorem dualCharacter_pairing {d N : ℕ} (χ : G → G →* Kˣ) (e : G ≃* G)
    (τ : K →+* ℂ) (q : G → Fin d → ZMod N)
    (value : (Fin d → ℤ) → G → ℂ)
    (hp : ∀ (hq : Function.Bijective q) (u : Fin d → ℤ) (y : G),
      τ (globalShiftChar χ q hq (fun j => (u j : ZMod N)) y : K) = value u y)
    (hq : Function.Bijective q) (u : Fin d → ℤ) (y : G) :
    τ (globalShiftChar (dualCharacter χ e) q hq (fun j => (u j : ZMod N)) y : K) =
      value u (e.symm y) := hp hq u (e.symm y)

end Q484.General

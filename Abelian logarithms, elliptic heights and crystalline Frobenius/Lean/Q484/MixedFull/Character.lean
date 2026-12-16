import Q484.Readout.ShiftInjective
import Q484.Readout.ShiftStandard
import Q484.Smooth.GlobalFrequencies

namespace Q484.Mixed
open Q484.Readout Q484.Smooth Matrix
variable {F : Type} [Field F] {N : ℕ} [NeZero N]

theorem divisionRoot_exp (σ : F →+* ℂ) (ζ : F)
    (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod N)) :
    σ ζ = Complex.exp (2 * Real.pi * Complex.I / N) := by
  let z := Complex.exp (2 * Real.pi * Complex.I / N)
  have hz : z ^ N = 1 := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one
  have hv : (1 : ZMod N).val = 1 % N := by
    simpa only [Nat.cast_one] using ZMod.val_natCast N 1
  rw [hζ, ← shiftStandard, hv]
  change z ^ (1 % N) = z
  have he := congrArg (fun n : ℕ => z ^ n) (Nat.mod_add_div 1 N)
  simpa only [pow_add, pow_mul, hz, one_pow, mul_one, pow_one] using he

variable (d : ℕ)
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem divisionCharacter (σ : F →+* ℂ) (ζ : F)
    (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1) :
    ∃ χ : G → G →* Fˣ, Function.Injective χ ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      ∀ a y, (χ a y : F) = ζ ^ (dotProduct a.toAdd y.toAdd).val := by
  let q := MulEquiv.refl G
  let H := fun u y : Fin d → ZMod N => dotProduct u y
  have h₁ : ∀ u v y, H (u+v) y = H u y + H v y := fun u v y => add_dotProduct u v y
  have h₂ : ∀ u y z, H u (y+z) = H u y + H u z := fun u y z => dotProduct_add u y z
  have nd : ∀ u, (∀ y, H u y = 0) → u = 0 := by
    intro u hu
    funext i
    simpa [H, dotProduct, Pi.single_apply] using hu (Pi.single i 1)
  have he := divisionRoot_exp σ ζ hζ
  obtain ⟨χ,hm,hp⟩ := shiftCharacter σ ζ hroot he q H h₁ h₂
  refine ⟨χ, shiftInjective σ q H h₁ nd χ hp, hm, ?_⟩
  intro a y
  apply σ.injective
  have hq : Function.Bijective (fun x => (q x).toAdd) := q.bijective
  let e := Equiv.ofBijective (fun x => (q x).toAdd) hq
  have h := hp hq (e a) y
  change σ (χ (e.symm (e a)) y : F) =
    Complex.exp (2 * Real.pi * Complex.I * ((dotProduct a.toAdd y.toAdd).val : ℂ) / N) at h
  rw [e.symm_apply_apply] at h
  rw [h, map_pow, he, ← Complex.exp_nat_mul]
  congr 1
  ring

end Q484.Mixed

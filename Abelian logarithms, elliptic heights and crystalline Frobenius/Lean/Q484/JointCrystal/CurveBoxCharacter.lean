import Q484.Readout.ShiftInjective

namespace Q484.JointCrystal
open Q484.Readout Q484.Smooth
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] (d : ℕ) {N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem curveBoxCharacter (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    ∃ χ₀ : G → G →* Kˣ, Function.Injective χ₀ ∧
      (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
      ∀ x y : G, (χ₀ x y : K) = ζ ^ (∑ i, x.toAdd i * y.toAdd i).val := by
  let q := MulEquiv.refl G
  let H := fun x y : Fin d → ZMod N => ∑ i, x i * y i
  have h₁ : ∀ x y z, H (x+y) z = H x z + H y z := by
    intros
    simp only [H, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have h₂ : ∀ x y z, H x (y+z) = H x y + H x z := by
    intros
    simp only [H, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hnd : ∀ x, (∀ y, H x y = 0) → x = 0 := by
    intro x hx
    funext i
    simpa [H,Pi.single_apply] using hx (Pi.single i 1)
  obtain ⟨χ₀,hχ,hc⟩ := shiftCharacter τ₀ ζ hζ h₀ q H h₁ h₂
  refine ⟨χ₀,shiftInjective τ₀ q H h₁ hnd χ₀ hc,hχ,?_⟩
  intro x y
  have hq : Function.Bijective (fun z => (q z).toAdd) := q.bijective
  let e := Equiv.ofBijective (fun z => (q z).toAdd) hq
  have h := hc hq (e x) y
  change τ₀ (χ₀ (e.symm (e x)) y : K) =
    Complex.exp (2 * Real.pi * Complex.I * ((H x.toAdd y.toAdd).val : ℂ) / N) at h
  rw [e.symm_apply_apply] at h
  apply τ₀.injective
  rw [h,map_pow,h₀,← Complex.exp_nat_mul]
  unfold H
  congr 1
  ring

end Q484.JointCrystal

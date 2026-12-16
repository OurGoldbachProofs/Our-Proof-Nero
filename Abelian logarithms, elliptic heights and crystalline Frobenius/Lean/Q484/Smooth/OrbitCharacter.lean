import Q484.Smooth.OrbitGeometric
import Q484.Readout.FourierLift
import Q484.PositiveSection.Period

namespace Q484.Smooth
open Matrix Q484.Readout Q484.PositiveSection

theorem orbitCharacter {I V G R T : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup G] [Fintype R] [DecidableEq R]
    {N d : ℕ} [NeZero N]
    (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (u : V)
    (H : Option I → (I → ℂ) →ₗ[ℂ] ℂ) (m : Option I → I → ℤ) (a : ℤ) (δ : ℂ)
    (hp : ∀ j y, H j (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
    (hu : H none (t u) = 2 * Real.pi * Complex.I * a + δ)
    (x : FullGrid I N) (l : T → (R → ZMod N) →ₗ[ZMod N] ZMod N)
    (v : R → ℤ) (θ : T → ℂ) (w : T → Fin d → ℂ)
    (z : T → (R → ℤ) →+ (Fin d → ℂ)) (r : T)
    (hx : gridCharacterResidue a m x = l r (fun i => ((-v) i : ZMod N)))
    (k : Fin d → ℕ) :
    Complex.exp (θ r) * (Complex.exp (-(x.1.val : ℂ) * δ / N) *
      (∏ j, character e exp (m j) (exp (t.symm (gridLog e t u x j))))) *
      (∏ j, (w r j + z r (-v) j) ^ k j / ((k j).factorial : ℂ)) =
      stationJetCoeff (fun i => Complex.exp (θ i + fourierLift (l i) (-v)))
        (fun i => w i + z i (-v)) r k := by
  rw [grid_value e exp ker t u H m a δ hp hu x, hx, ← fourierLift_exp (l r) (-v)]
  simp only [stationJetCoeff, Complex.exp_add, Pi.add_apply]

end Q484.Smooth

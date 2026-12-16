import Q484.Smooth.GlobalSignedResidue
import Q484.Smooth.GlobalPhysical

namespace Q484.Smooth
open Q484.Compression MvPolynomial

theorem globalSigned_phase {ι σ K : Type} [DecidableEq ι] [Fintype σ] [Field K]
    {N : ℕ} [NeZero N] (τ : K →+* ℂ) (ζ : K)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N)) (s : ℤ) (a : ZMod N)
    (S : Finset (Finset ι)) (E : Matrix ↥S σ ℂ) (r : ι → ℂ) (n : ℕ) :
    phaseCoupling n (fun j => τ ((ζ ^ s) ^ a.val) * expWeight j)
        (phase S (rowForm ((s : ℂ) • E)) r) =
      phaseCoupling n (fun j => ZMod.stdAddChar a ^ s * expWeight j * (s : ℂ)^j)
        (phase S (rowForm E) r) := by
  have hr (c : ↥S) : rowForm ((s : ℂ) • E) c = C (s : ℂ) * rowForm E c := by
    simp only [rowForm, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  have hp : phase S (rowForm ((s : ℂ) • E)) r = C (s : ℂ) * phase S (rowForm E) r := by
    simp only [phase, hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _
  rw [hp, globalSignedRoot τ ζ hζ s a]
  simp only [phaseCoupling, mul_pow, map_mul, map_pow, mul_assoc]

end Q484.Smooth

import Q484.Compression.ExpSplit
import Q484.Compression.PhaseSub
import Q484.Smooth.PhaseAction

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth MvPolynomial

variable {κ L σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq σ]

theorem signed_phase (s : ℤ) (u : κ → L → ℂ × (σ → ℂ)) (x : κ → ℤ)
    (l : L) (n : ℕ) :
    let z := (∑ a, (x a : ℂ) • u a) l
    let z' := (∑ a, ((s * x a : ℤ) : ℂ) • u a) l
    phaseCoupling n (fun j => Complex.exp z'.1 * expWeight j) (phaseLinear z'.2) =
      phaseCoupling n (fun j => Complex.exp z.1 ^ s * expWeight j * (s : ℂ) ^ j)
        (phaseLinear z.2) := by
  intro z z'
  have hz : z' = (s : ℂ) • z := by
    unfold z' z
    simp only [Int.cast_mul, mul_smul, ← Finset.smul_sum, Pi.smul_apply]
  have he : Complex.exp z'.1 = Complex.exp z.1 ^ s := by
    rw [hz, Prod.smul_fst, smul_eq_mul, Complex.exp_int_mul]
  have hl : phaseLinear z'.2 = C (s : ℂ) * phaseLinear z.2 := by
    rw [hz, Prod.smul_snd]
    simp only [phaseLinear, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  rw [he, hl]
  simp only [phaseCoupling, map_mul, map_pow, mul_pow, mul_assoc]

end Q484.Corners

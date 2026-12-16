import Q484.Readout.FrequencyAction
import Q484.Readout.LevelRoot
import Q484.Readout.GridPhase

namespace Q484.Readout
open Q484.Upper Q484.Quant

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra Ω ℂ] {I : Type} [Fintype I] [DecidableEq I]
    {N : ℕ} [NeZero N]

theorem root_phase_mul {L : Type} [Field L] (ζ : L) (hζ : ζ ^ N = 1)
    (a b : ZMod N) : (ζ ^ a.val) ^ b.val = ζ ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul]
  have h (n : ℕ) : ζ ^ n = ζ ^ (n % N) := by
    calc
      _ = ζ ^ (n % N + N * (n / N)) := congrArg (ζ ^ ·) (Nat.mod_add_div n N).symm
      _ = _ := by rw [pow_add, pow_mul, hζ, one_pow, mul_one]
  exact h _

theorem conjugate_phase (L : IntermediateField K Ω) [NumberField L]
    (ζ : L) (hζ : ζ ^ N = 1)
    (hz : towerEmbedding L ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (ρ : (L ≃ₐ[K] L) →* CoordinateAut I N)
    (g : L ≃ₐ[K] L) (κ : (ZMod N)ˣ) (hg : g ζ = ζ ^ (κ : ZMod N).val)
    (k : ℕ) (f : Fin k → (I → ZMod N) →ₗ[ZMod N] ZMod N)
    (v : (Fin k → I) → ZMod N) :
    let a := frequencyPair (fun i => frequencyAction ρ κ g (f i))
      ((κ ^ (1 - (k : ℤ))) • (orderedTensor (ZMod N) I k (ρ g) v))
    orbitEmbedding (towerEmbedding L) g (ζ ^ (frequencyPair f v).val) =
      Complex.exp (2 * Real.pi * Complex.I * a.val / N) := by
  dsimp only
  rw [frequencyPair_action]
  change towerEmbedding L (g (ζ ^ (frequencyPair f v).val)) = _
  rw [map_pow, hg, root_phase_mul ζ hζ, map_pow, hz, ← Complex.exp_nat_mul]
  congr 1
  ring

end Q484.Readout

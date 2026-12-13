import GapsSieveBase
import GapsSieveHarmonic
open Finset Filter
namespace Gaps.Sieve
noncomputable section
variable {K : ℕ}

def pairEntry (W N : ℕ) (i j k : Fin K) (d : ℕ) : ℝ :=
  if k = i ∨ k = j then
    if d ≤ ⌊(N:ℝ)^(1/5:ℝ)⌋₊ then
      weightedMass W N (1/20) (varG K) / mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊ else 0
  else if d ≤ ⌊(N:ℝ)^(1/20:ℝ)⌋₊ then varG K (Real.log d / Real.log N) else 0

def pairEnvelope (W N : ℕ) (i j : Fin K) (d : Fin K → ℕ) : ℝ :=
  ∏ k, pairEntry W N i j k (d k)

theorem pair_mass_lower {C : ℝ} :
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C →
      varB W N / 5 ≤ mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊ := by
  filter_upwards [harmonic_asymp (C := C) (s := 1/5) (ε := 1) (by norm_num) one_pos]
    with N hN
  intro W hw h
  have hp := Nat.totient_pos.mpr hw
  apply le_of_mul_le_mul_left _ (show 0 < (W:ℝ) / W.totient by positivity)
  convert (hN W hw h).1 using 1
  unfold varB
  field_simp

#print axioms pair_mass_lower
end
end Gaps.Sieve

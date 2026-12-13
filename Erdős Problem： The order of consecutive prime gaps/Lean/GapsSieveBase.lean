import GapsSieveCRTBase
import GapsSieveVarAPI
import GapsBase
open Finset Filter
open scoped Classical
namespace Gaps.Sieve
noncomputable section
variable {K : ℕ}
def box (K W N : ℕ) := Fintype.piFinset (fun _ : Fin K => support W N)
def taper (s : ℝ) := max 0 (min 1 ((1 / 20 - s) / (1 / 20 - 1 / 32)))
def y (N : ℕ) (d : Fin K → ℕ) : ℝ :=
  taper (∑ i, Real.log (d i) / Real.log N) *
  ∏ i, varG K (Real.log (d i) / Real.log N)
def poly (W N : ℕ) (H : Fin K → ℕ) (f : (Fin K → ℕ) → ℝ) (n : ℕ) :=
  ∑ d ∈ box K W N, f d * crtFactor H d n
def diag (W N : ℕ) (f : (Fin K → ℕ) → ℝ) :=
  ∑ d ∈ box K W N, f d ^ 2 * ∏ i, ((d i).totient:ℝ)⁻¹
def raw (W N : ℕ) (H : Fin K → ℕ) (n : ℕ) := poly W N H (y N) n ^ 2
structure Good (w W N : ℕ) (H : Fin K → ℕ) : Prop where
  pos : 0 < W
  small : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W
  inj : ∀ p : ℕ, p.Prime → ¬p ∣ W → Function.Injective (fun i => H i % p)
  bound : ∀ i, (H i : ℝ) ≤ Real.log N
end
end Gaps.Sieve

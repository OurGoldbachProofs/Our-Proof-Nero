import SymPort
import SymHarmonic
import SymDensityExample
import SymAlternateLocal
import SymAlternateCount
open Filter Topology
open scoped Classical
namespace SymPrime

theorem oscillation_of_noBias (noBias : NoBias) {R : Set ℕ} (hr : Bohr R)
    {L : ℕ → ℕ} (hl : Tendsto L atTop atTop) (B : ℝ) :
    density {k | B < harmonic R L k 1 ∧ B < harmonic R L k (-1)} 1 :=
  lift_density noBias hr (fun _ h => both_local hl B h)

theorem alternation_of_noBias (noBias : NoBias) {R : Set ℕ} (hr : Bohr R)
    {L : ℕ → ℕ} (hl : Tendsto L atTop atTop) (t : ℕ) {σ : ℝ}
    (hs : σ=1 ∨ σ= -1) :
    density {k | ∃ r : Fin t → ℕ, StrictMono r ∧ ∀ n,
      radius R L k (((-1:ℝ)^n.val)*σ) (r n)} 1 :=
  lift_density noBias hr (fun _ h => alternate_local hl t hs h)

theorem density_of_noBias (noBias : NoBias) :
    density {k | goodPrime k} 0 ∧ density {k | midpointConvex k} 0 :=
  prime_density_zero_positive (oscillation_of_noBias noBias bohr_positive tendsto_id 1)

theorem many_changes_of_noBias (noBias : NoBias) (t : ℕ) :
    density {k | (changes k).card < t} 0 :=
  changes_density (alternation_of_noBias noBias bohr_positive tendsto_id (t+1) (Or.inl rfl))
#print axioms oscillation_of_noBias
#print axioms density_of_noBias
#print axioms many_changes_of_noBias
end SymPrime

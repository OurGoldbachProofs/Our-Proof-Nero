import SymSynthesis
import SymMidpoint
open Filter MeasureTheory Topology
open scoped Classical
namespace SymPrime

theorem noBias : NoBias := Sym.Midpoint.no_bad

/-- Both signs occur on sets of radii with divergent harmonic sums,
almost surely under any stationary limit obeying the sieve bound. -/
theorem stationary_oscillation {P : Measure Ω} [IsProbabilityMeasure P]
    (inv : MeasurePreserving (shift 1) P P)
    (mon : ∀ᵐ ω ∂P, ω 0 = 0 ∧ Monotone ω)
    (hi : Integrable (fun ω : Ω => ω 1) P) (hs : Sieve P)
    {R : Set ℕ} (hr : Bohr R) : ∀ᵐ ω ∂P, bothSigns R ω :=
  both_ae noBias inv mon hi hs hr

/-- Simultaneous sign oscillations in every diverging window along a Bohr set. -/
theorem oscillation {R : Set ℕ} (hr : Bohr R) {L : ℕ → ℕ}
    (hl : Tendsto L atTop atTop) (B : ℝ) :
    density {k | B < min (harmonic R L k 1) (harmonic R L k (-1))} 1 := by
  simpa only [lt_min_iff] using oscillation_of_noBias noBias hr hl B

theorem alternation {R : Set ℕ} (hr : Bohr R) {L : ℕ → ℕ}
    (hl : Tendsto L atTop atTop) (t : ℕ) {σ : ℝ} (hs : σ=1 ∨ σ= -1) :
    density {k | ∃ r : Fin t → ℕ, StrictMono r ∧ ∀ n,
      radius R L k (((-1:ℝ)^n.val)*σ) (r n)} 1 :=
  alternation_of_noBias noBias hr hl t hs

/-- The Erdős–Pomerance conjecture and the midpoint-convex analogue. -/
theorem symmetric_primes : density {k | goodPrime k} 0 ∧ density {k | midpointConvex k} 0 :=
  density_of_noBias noBias

theorem many_changes (t : ℕ) : density {k | (changes k).card < t} 0 :=
  many_changes_of_noBias noBias t

#print axioms stationary_oscillation
#print axioms oscillation
#print axioms alternation
#print axioms symmetric_primes
#print axioms many_changes
end SymPrime

import SymDensity
open Finset Filter Topology
open scoped Classical
namespace SymPrime

theorem bohr_positive : Bohr (Set.Ioi 0) := by
  refine ⟨1,0,Set.univ,isOpen_univ,Set.mem_univ _,?_⟩
  intro i
  simp

theorem harmonic_positive (L : ℕ → ℕ) (k : ℕ) (σ : ℝ) :
    harmonic (Set.Ioi 0) L k σ = harmonic Set.univ L k σ := by
  have h : radius (Set.Ioi 0) L k σ = radius Set.univ L k σ := by
    funext i
    apply propext
    simp [radius]
  rw [harmonic,harmonic,h]

theorem prime_density_zero_positive
    (h : density {k | 1 < harmonic (Set.Ioi 0) id k 1 ∧ 1 < harmonic (Set.Ioi 0) id k (-1)} 1) :
    density {k | goodPrime k} 0 ∧ density {k | midpointConvex k} 0 :=
  prime_density_zero (by simpa only [harmonic_positive] using h)

#print axioms prime_density_zero_positive
end SymPrime

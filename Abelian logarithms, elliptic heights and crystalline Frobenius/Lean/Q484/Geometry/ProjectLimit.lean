import Q484.Geometry.Limit

namespace Q484.Geometry
open Filter Topology

variable {P Q ρ δ L : Type*} [AddCommGroup P] [AddCommGroup Q]
  [Fintype ρ] [Fintype δ] [NontriviallyNormedField L]

/-- Parameter limits descend along an additive projection whose selected
coordinates agree on sufficiently deep multiples. -/
theorem parameterLimit_project (p : ℕ) (π : P →+ Q) (j : ρ ↪ δ)
    (t : P → δ → L) (s : Q → ρ → L)
    (hcompat : ∀ x : P, ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m →
      ∀ᶠ k : ℕ in atTop, (t ((p^k) • ((m*n) • x))) ∘ j =
        s (π ((p^k) • ((m*n) • x))))
    (x : P) (v : δ → L) (hv : ParameterLimit (K := L) p t x v) :
    ParameterLimit (K := L) p s (π x) (v ∘ j) := by
  obtain ⟨a, ha, ht⟩ := hv
  obtain ⟨b, hb, hs⟩ := hcompat x
  refine ⟨a*b, Nat.mul_pos ha hb, ?_⟩
  intro m hm
  have h := ht (m*b) (Nat.mul_pos hm hb)
  rw [Nat.mul_assoc, Nat.mul_comm b a] at h
  have he := hs (m*a) (Nat.mul_pos hm ha)
  rw [Nat.mul_assoc] at he
  apply tendsto_pi_nhds.mpr
  intro i
  have hi := tendsto_pi_nhds.mp h (j i)
  refine hi.congr' ?_
  filter_upwards [he] with k hk
  rw [map_nsmul, map_nsmul] at hk
  exact congrArg (fun u : ρ → L => ((p : L)^k)⁻¹ • u i) hk

end Q484.Geometry

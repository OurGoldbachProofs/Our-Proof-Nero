import Q473Plus.Exact.OrbitBasis
import Q473Plus.Exact.OrbitColumns

namespace Q473Plus.Exact
open Matrix Module Topology
variable {p : ℕ} [Fact p.Prime] {V ι I K G : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [Fintype ι] [DecidableEq ι] [Finite I] [Finite K]

theorem orbitSelection (P : Submodule ℤ_[p] V) (op : (P : Set V) ∈ 𝓝 (0 : V))
    (e : (ι → ℤ_[p]) ≃ₗ[ℤ_[p]] P) (dim : finrank ℚ_[p] V = Fintype.card ι)
    (C : Set V) (hc : IsCompact C) (coord : I → K → V → ℚ_[p])
    (cont : ∀ i j, Continuous (coord i j)) (act : G → V → V)
    (v : (G × I) → primitiveTuples C coord → ι → ℤ_[p])
    (cv : ∀ t, Continuous (v t))
    (repr : ∀ t y, (e (v t y)).val = act t.1 (y.val t.2))
    (full : ∀ y : primitiveTuples C coord,
      Submodule.span ℚ_[p] (Set.range fun t : G × I => act t.1 (y.val t.2)) = ⊤) :
    ∃ U : Submodule ℤ_[p] V, (U : Set V) ∈ 𝓝 0 ∧
      ∀ M : Submodule ℤ_[p] V, (M : Set V) ⊆ C →
        (∀ i, ∃ x ∈ M, ∃ j, ‖coord i j x‖ = 1) →
        (∀ g x, x ∈ M → act g x ∈ M) → U ≤ M := by
  have span (y : primitiveTuples C coord) :
      Submodule.span ℚ_[p] (Set.range fun t => (e (v t y)).val) = ⊤ := by
    simp only [repr]
    exact full y
  choose u hu using fun y => orbitBasis P e dim (fun t => v t y) (span y)
  let A := fun x y => Matrix.of fun i j => v (u x j) y i
  apply orbitColumns P op e C hc coord cont act A _ hu
  · intro x y j
    exact ⟨(u x j).1,(u x j).2,repr _ _⟩
  · intro x
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => (continuous_apply i).comp (cv (u x j))

end Q473Plus.Exact

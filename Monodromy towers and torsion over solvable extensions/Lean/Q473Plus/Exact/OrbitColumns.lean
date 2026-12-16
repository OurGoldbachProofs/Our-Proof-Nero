import Q473Plus.Exact.OrbitInner
import Q473Plus.Exact.PrimitiveTuples

namespace Q473Plus.Exact
open Matrix Topology
variable {p : ℕ} [Fact p.Prime] {V I K ι G : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    [Finite I] [Finite K] [Fintype ι] [DecidableEq ι]

theorem orbitColumns (P : Submodule ℤ_[p] V) (op : (P : Set V) ∈ 𝓝 (0 : V))
    (e : (ι → ℤ_[p]) ≃ₗ[ℤ_[p]] P)
    (C : Set V) (hc : IsCompact C) (coord : I → K → V → ℚ_[p])
    (cont : ∀ i j, Continuous (coord i j)) (act : G → V → V)
    (A : primitiveTuples C coord → primitiveTuples C coord → Matrix ι ι ℤ_[p])
    (det : ∀ x, Continuous fun y => (A x y).det)
    (basis : ∀ x, (A x x).det ≠ 0)
    (columns : ∀ x y j, ∃ g i, (e ((A x y)ᵀ j)).val = act g (y.val i)) :
    ∃ U : Submodule ℤ_[p] V, (U : Set V) ∈ 𝓝 0 ∧
      ∀ M : Submodule ℤ_[p] V, (M : Set V) ⊆ C →
        (∀ i, ∃ x ∈ M, ∃ j, ‖coord i j x‖ = 1) →
        (∀ g x, x ∈ M → act g x ∈ M) → U ≤ M := by
  letI := isCompact_iff_compactSpace.mp (compactPrimitiveTuples C hc coord cont)
  obtain ⟨U,hu,hU⟩ := orbitInner P op e A det basis
  refine ⟨U,hu,?_⟩
  intro M sub prim stable
  choose z hz hit using prim
  let y : primitiveTuples C coord := ⟨z,fun i => ⟨sub (hz i),hit i⟩⟩
  apply hU y
  intro x v
  have eq : A x y *ᵥ v = ∑ j, v j • (A x y)ᵀ j := by
    ext i
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  let f := P.subtype.comp e.toLinearMap
  change f (A x y *ᵥ v) ∈ M
  rw [eq,map_sum]
  apply M.sum_mem
  intro j _
  rw [map_smul]
  apply M.smul_mem
  obtain ⟨g,i,h⟩ := columns x y j
  change (e ((A x y)ᵀ j)).val ∈ M
  rw [h]
  exact stable g _ (hz i)

end Q473Plus.Exact

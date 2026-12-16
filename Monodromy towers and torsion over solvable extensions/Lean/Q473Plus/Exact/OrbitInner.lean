import Q473Plus.Exact.InnerBall
import Q473Plus.Exact.ScaledOpen

namespace Q473Plus.Exact
open Matrix Topology Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {V X ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [CompactSpace X]

theorem orbitInner (P : Submodule ℤ_[p] V) (op : (P : Set V) ∈ 𝓝 (0 : V))
    (e : (ι → ℤ_[p]) ≃ₗ[ℤ_[p]] P)
    (A : X → X → Matrix ι ι ℤ_[p])
    (cont : ∀ x, Continuous fun y => (A x y).det)
    (basis : ∀ x, (A x x).det ≠ 0) :
    ∃ U : Submodule ℤ_[p] V, (U : Set V) ∈ 𝓝 0 ∧
      ∀ y (M : Submodule ℤ_[p] V),
        (∀ x v, (e (A x y *ᵥ v)).val ∈ M) → U ≤ M := by
  obtain ⟨c,hc⟩ := innerBall A cont basis
  refine ⟨scaled (p : ℤ_[p]) c P,scaledOpen P op c,?_⟩
  intro y M incl
  let f := P.subtype.comp e.toLinearMap
  have mem := hc y (M.comap f) incl
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz⟩ := e.surjective ⟨x,hx⟩
  have h : f ((p : ℤ_[p])^c • z) ∈ M := mem z
  rw [map_smul] at h
  have eq : f z = x := congrArg Subtype.val hz
  rw [eq] at h
  exact h

end Q473Plus.Exact

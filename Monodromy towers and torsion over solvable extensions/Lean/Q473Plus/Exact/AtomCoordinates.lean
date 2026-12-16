import Q473Plus.Exact.TransportScale
import Q473Plus.Exact.CoordinateDepth
import Q473Plus.Exact.ScaleBack
import Q473Plus.Exact.CompactStates
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {A V R : Type*} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [Fintype R]
    (E : A ≃ₗ[ℚ_[p]] V) (b : Basis R ℚ_[p] V)

noncomputable def atomCoord (i : SimpleIndex ℚ_[p] A) (j : R) : V →ₗ[ℚ_[p]] ℚ_[p] :=
  (b.coord j).comp (E.toLinearMap.comp ((atomProj i).comp E.symm.toLinearMap))

theorem coord_diag (a : SimpleIndex ℚ_[p] A → ℚ_[p]) (i : SimpleIndex ℚ_[p] A) (j : R) (x : V) :
    atomCoord E b i j (transportScale E a x) = a i * atomCoord E b i j x := by
  change b.coord j (E (atomProj i (E.symm (E (atomScale a (E.symm x)))))) = _
  rw [E.symm_apply_apply,atom_scale_diag,map_smul,map_smul]
  rfl

theorem coord_active (L : Submodule ℤ_[p] V) (full : Submodule.span ℚ_[p] (L : Set V) = ⊤)
    (i : SimpleIndex ℚ_[p] A) : ∃ x ∈ L, ∃ j, atomCoord E b i j x ≠ 0 := by
  by_contra! h
  have z (x : V) (j : R) : atomCoord E b i j x = 0 := by
    have sub : Submodule.span ℚ_[p] (L : Set V) ≤ LinearMap.ker (atomCoord E b i j) :=
      Submodule.span_le.mpr (fun y hy => h y hy j)
    exact sub (show x ∈ Submodule.span ℚ_[p] (L : Set V) by rw [full];trivial)
  apply i.property.ne_bot
  apply bot_unique
  intro x hx
  change x = 0
  apply E.injective
  apply b.ext_elem
  intro j
  have t := z (E x) j
  change b.repr (E (atomProj i (E.symm (E x)))) j = 0 at t
  rw [E.symm_apply_apply,atom_left i hx] at t
  simpa using t

theorem coord_detect (U : LieIdeal ℚ_[p] A) (hu : IsAtom U) :
    ∃ i, ∀ x ∈ Uᶜ, ∀ j, atomCoord E b i j (E x) = 0 := by
  refine ⟨⟨U,hu⟩,?_⟩
  intro x hx j
  change b.coord j (E (atomProj ⟨U,hu⟩ (E.symm (E x)))) = 0
  rw [E.symm_apply_apply,atom_zero ⟨U,hu⟩ hx,map_zero,map_zero]
end Q473Plus.Exact

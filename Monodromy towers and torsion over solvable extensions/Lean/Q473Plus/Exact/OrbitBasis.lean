import Mathlib

namespace Q473Plus.Exact
open Module Matrix
variable {p : ℕ} [Fact p.Prime] {V ι T : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [Fintype ι] [DecidableEq ι]

theorem orbitBasis (P : Submodule ℤ_[p] V) (e : (ι → ℤ_[p]) ≃ₗ[ℤ_[p]] P)
    (dim : finrank ℚ_[p] V = Fintype.card ι)
    (v : T → ι → ℤ_[p])
    (full : Submodule.span ℚ_[p] (Set.range fun t => (e (v t)).val) = ⊤) :
    ∃ u : ι → T, (Matrix.of fun i j => v (u j) i).det ≠ 0 := by
  classical
  obtain ⟨s,sub,span,li⟩ := exists_linearIndependent ℚ_[p] (Set.range fun t => (e (v t)).val)
  have hspan : ⊤ ≤ Submodule.span ℚ_[p] (Set.range ((↑) : s → V)) := by
    rw [Subtype.range_coe,span,full]
  let B := Basis.mk li hspan
  letI : Fintype s := FiniteDimensional.fintypeBasisIndex B
  let a := Fintype.equivOfCardEq (show Fintype.card ι = Fintype.card s by
    rw [← dim,finrank_eq_card_basis B])
  choose u hu using fun i => sub (a i).property
  refine ⟨u,Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col ?_)⟩
  let f := P.subtype.comp e.toLinearMap
  change LinearIndependent ℤ_[p] (fun j => v (u j))
  apply LinearIndependent.of_comp f
  have eq : f ∘ (fun j => v (u j)) = ((↑) : s → V) ∘ a := funext hu
  rw [eq]
  exact (li.comp a a.injective).restrict_scalars' ℤ_[p]

end Q473Plus.Exact

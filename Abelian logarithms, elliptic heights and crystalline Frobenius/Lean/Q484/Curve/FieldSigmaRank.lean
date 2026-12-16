import Q484.Curve.SigmaBlocks
import Q484.Curve.FieldEndBasis

namespace Q484.Curve
noncomputable section
open Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] fieldPointModule endTensorModule endTensorTower

variable {G R : Type*} [AddCommGroup G] [AddCommGroup R] [Module ℚ R] {m : ℕ}

theorem sigmaEvaluation_rank (f : Fin m → R →ₗ[ℚ] ℚ ⊗[ℤ] G)
    (h : Function.Injective (sigmaEvaluation f)) :
    finrank ℚ (LinearMap.range (sigmaEvaluation f)) = m * finrank ℚ R ∧
    LinearMap.range (sigmaEvaluation f) = ⨆ i, LinearMap.range (f i) ∧
    ∀ y ∈ LinearMap.range (sigmaEvaluation f),
      ∃! x : ∀ i, LinearMap.range (f i), ∑ i, (x i).val = y := by
  classical
  refine ⟨?_,?_,?_⟩
  · rw [← (LinearEquiv.ofInjective (sigmaEvaluation f) h).finrank_eq]
    by_cases hf : Module.Finite ℚ R
    · rw [Module.finrank_pi_fintype]
      simp
    rw [Module.finrank_of_not_finite hf,mul_zero]
    cases m with
    | zero => exact Module.finrank_zero_of_subsingleton
    | succ n =>
      apply Module.finrank_of_not_finite
      intro hpi
      exact hf (Module.Finite.of_surjective
        (LinearMap.proj (0 : Fin (n+1)) : (Fin (n+1) → R) →ₗ[ℚ] R)
        (fun x => ⟨fun _ => x,rfl⟩))
  · apply le_antisymm
    · rintro _ ⟨u,rfl⟩
      change (∑ i, f i (u i)) ∈ _
      exact Submodule.sum_mem _ fun i _ =>
        (le_iSup (fun j => LinearMap.range (f j)) i : LinearMap.range (f i) ≤ _)
          (show f i (u i) ∈ LinearMap.range (f i) from ⟨u i,rfl⟩)
    · apply iSup_le
      rintro i _ ⟨x,rfl⟩
      refine ⟨Pi.single i x,?_⟩
      change (∑ j, f j ((Pi.single i x : Fin m → R) j)) = _
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
  · rintro _ ⟨u,rfl⟩
    refine ⟨fun i => ⟨f i (u i), u i,rfl⟩,rfl,?_⟩
    intro x hx
    have ex : ∀ i, ∃ t, f i t = (x i).val := fun i => (x i).property
    choose t ht using ex
    have eq : t = u := by
      apply h
      change (∑ i, f i (t i)) = _
      exact (Finset.sum_congr rfl fun i _ => ht i).trans hx
    subst t
    funext i
    exact Subtype.ext (ht i).symm

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] (A : AbelianVariety F)
  (S : Subalgebra ℚ (ℚ ⊗[ℤ] fieldEndRing A F)) (v : Fin m → A.points)

def fieldSigmaRow (i : Fin m) : S.toSubmodule →ₗ[ℚ] ℚ ⊗[ℤ] A.points where
  toFun x := x.val • rationalTensor A.points (v i)
  map_add' x y := add_smul x.val y.val _
  map_smul' c x := by
    change (c • x.val) • rationalTensor A.points (v i) =
      c • (x.val • rationalTensor A.points (v i))
    rw [smul_assoc]

theorem fieldSigmaInjective
    (inj : ∀ u : Fin m → ℚ ⊗[ℤ] fieldEndRing A F,
      (∑ i, u i • rationalTensor A.points (v i)) = 0 → u = 0) :
    Function.Injective (sigmaEvaluation (A := A.points) (R := ↥S.toSubmodule) (m := m) (fieldSigmaRow A S v)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have eq := inj (fun i => (u i).val) hu
  funext i
  exact Subtype.ext (congrFun eq i)

theorem fieldSigmaRank
    (inj : ∀ u : Fin m → ℚ ⊗[ℤ] fieldEndRing A F,
      (∑ i, u i • rationalTensor A.points (v i)) = 0 → u = 0) :
    finrank ℚ (LinearMap.range (sigmaEvaluation (A := A.points) (R := ↥S.toSubmodule) (m := m) (fieldSigmaRow A S v))) = m * finrank ℚ S.toSubmodule ∧
    LinearMap.range (sigmaEvaluation (A := A.points) (R := ↥S.toSubmodule) (m := m) (fieldSigmaRow A S v)) =
      ⨆ i, LinearMap.range (fieldSigmaRow A S v i) ∧
    ∀ y ∈ LinearMap.range (sigmaEvaluation (A := A.points) (R := ↥S.toSubmodule) (m := m) (fieldSigmaRow A S v)),
      ∃! x : ∀ i, LinearMap.range (fieldSigmaRow A S v i), ∑ i, (x i).val = y :=
  sigmaEvaluation_rank (G := A.points) (R := ↥S.toSubmodule) (m := m) (fieldSigmaRow A S v) (fieldSigmaInjective A S v inj)

end
end Q484.Curve



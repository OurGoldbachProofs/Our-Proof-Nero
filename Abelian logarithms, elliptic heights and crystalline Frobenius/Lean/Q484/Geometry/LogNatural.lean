import Q484.Geometry.LogLinear
import Q484.Geometry.ExpDerivative
import Q484.Geometry.PullChart

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
attribute [local instance] ambientTopology

variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {d b : ℕ}
    (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (B : E.parameters (Fin b))

variable [CharZero L] [CompleteSpace L] [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem normalizedLog_change (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hB : E.ambientCoord B (0 : E.ambientPoints L) = 0)
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log)
    (log' : E.points →+ (Fin b → L)) (hn' : E.normalizedLog p B log')
    (x : E.points) :
    log' x = Matrix.toLin' ((E.coordinateMatrix C good B).map (algebraMap K L)) (log x) := by
  obtain ⟨exp,he,h0,ha,hd,han⟩ := E.local_exp_all p L C good
  have hT := E.exp_derivative C good B exp he h0 hd (fun _ D => han D)
  exact E.log_linear_of_derivative C good B p exp he h0 ha hd (han C) _ hT hB log hn log' hn' x

variable {A' : AbelianVariety K} (F : VectorExtension A') (f : E.total ⟶ F.total) [IsMonHom f]

def pointMap : E.points →+ F.points where
  toFun x := Additive.ofMul (x.toMul ≫ f)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp (X := fieldSource K) f)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f)

theorem normalizedLog_natural (D : F.parameters (Fin b)) (goodD : F.goodParameters D)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log)
    (log' : F.points →+ (Fin b → L)) (hn' : F.normalizedLog p D log')
    (x : E.points) :
    log' (E.pointMap F f x) = Matrix.toLin'
      ((E.coordinateMatrix C good (D.pull f (MonObj.one_comp (X := fieldSource K) f))).map
        (algebraMap K L)) (log x) := by
  let P := E.pointMap F f
  let R := D.pull f (MonObj.one_comp (X := fieldSource K) f)
  have hcoord : E.parameterValues (L := L) R = F.parameterValues D ∘ P := by
    funext y
    change E.parameterValues R y = F.parameterValues D (P y)
    unfold parameterValues
    have hmem : pointSupport E.total y.toMul ∈ R.U ↔ pointSupport F.total (P y).toMul ∈ D.U :=
      Iff.rfl
    by_cases hy : pointSupport E.total y.toMul ∈ R.U
    · rw [dite_eq_left hy, dite_eq_left (hmem.mp hy)]
      exact funext fun i => congrArg (algebraMap K L) (D.pull_evalK f _ y.toMul hy i)
    · rw [dite_eq_right hy, dite_eq_right (mt hmem.mpr hy)]
  have hz : E.ambientCoord R (0 : E.ambientPoints L) = 0 := by
    rw [← map_zero (restrictPoints E.total (fieldPointArrow K L)), E.ambientCoord_extend,
      hcoord, Function.comp_apply, map_zero]
    funext i
    rw [parameterValues, dite_eq_left D.he]
    exact (congrArg (algebraMap K L) (goodD.1 i)).trans (map_zero _)
  have hlim : E.normalizedLog p R (log'.comp P) := by
    intro y
    obtain ⟨n,hnn,hy⟩ := hn' (P y)
    refine ⟨n,hnn,fun m hm => ?_⟩
    rw [hcoord]
    simpa only [Function.comp_apply, AddMonoidHom.comp_apply, map_nsmul] using hy m hm
  exact E.normalizedLog_change C good R p hz log hn (log'.comp P) hlim x

end
end Q484.Geometry.VectorExtension


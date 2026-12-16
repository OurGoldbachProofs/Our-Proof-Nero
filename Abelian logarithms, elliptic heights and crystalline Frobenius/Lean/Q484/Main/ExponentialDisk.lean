import Q484.Main.UniformTranslation

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology

variable {I K L : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    [NontriviallyNormedField L] [Algebra K L] (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] {d : ℕ}

abbrev projectAmbient (L : Type) [Field L] [Algebra K L] :
    E.ambientPoints L →+ A.pointsOver L :=
  E.project (Over.mk (fieldSpecMap K L))

/-- A single closed ball works for all torsion lifts, independently of their order. -/
theorem exp_disk (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (hf : f ≫ projection I K = A.variety.hom)
    (cross : translationCross L f) (i : I)
    (exp : (Fin d → L) → E.ambientPoints L) (he : ContinuousAt exp 0) (h0 : exp 0 = 0) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ v : Fin d → L, ‖v‖ ≤ r →
      ∀ (T : E.ambientPoints L) (n : ℕ), 0 < n → n • T = 0 →
      inChart ((projectAmbient E L T).toMul.left ≫ f) i →
      inChart ((projectAmbient E L (T + exp v)).toMul.left ≫ f) i ∧
      ∀ z, Normalized ((projectAmbient E L (T + exp v)).toMul.left ≫ f) z → c ≤ ‖z i‖ := by
  obtain ⟨c,hc,h⟩ := torsion_near L f p cor dense M hf cross i
  have hπ : Continuous (projectAmbient E L) := E.continuous_project
  have ht : Tendsto (fun v => projectAmbient E L (exp v)) (𝓝 0) (𝓝 0) := by
    have h' := (hπ.continuousAt.comp (x := 0) he).tendsto
    rw [Function.comp_apply,h0,map_zero] at h'
    exact h'
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (ht.eventually h)
  refine ⟨c,r/2,hc,half_pos hr,?_⟩
  intro v hv T n hn hT hi
  have hv' : dist v 0 < r := by rw [dist_zero_right]; exact hv.trans_lt (half_lt_self hr)
  have hk : n • projectAmbient E L T = 0 := by rw [← map_nsmul, hT, map_zero]
  rw [map_add]
  exact hball hv' (projectAmbient E L T) n hn hk hi

end
end Q484.Main


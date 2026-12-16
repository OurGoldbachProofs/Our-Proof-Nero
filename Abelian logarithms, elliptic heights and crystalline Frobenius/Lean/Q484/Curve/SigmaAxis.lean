import Q484.Curve.LogSpanActual
import Q484.Curve.StollChart
import Q484.Curve.StollSchemeGGK
import Q484.Geometry.AmbientLog

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry Q484.Local Q484.Rank Module
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology AbelianVariety.ambientTopology fieldPointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra k L]

theorem sigma_axis (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (A : AbelianVariety k) {d : ℕ} (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (j : Fin d) (W : Set (A.pointsOver L)) (hW : W ∈ 𝓝 0) :
    ∀ᶠ n : ℕ in atTop, ∃ x : A.points,
      restrictPoints A.variety (fieldPointArrow k L) x ∈ W ∧ A.parameterValues (L := L) C x = (p : L)^n • (Pi.single j 1 : Fin d → L) := by
  let E := A.trivialExtension
  letI : TopologicalSpace (E.ambientPoints L) := fieldPointTopology L E.total
  obtain ⟨_,ultra,hc,_⟩ := local_norm p L
  obtain ⟨s,hs,hs0,_,hts,_,_⟩ := ambientInverse p E C ultra (A.trivial_goodParameters C good)
  have ts : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [hs0] using hs.tendsto
  let v := (Pi.single j 1 : Fin d → L)
  have lim : Tendsto (fun n : ℕ => (p : L)^n • v) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).smul
      (tendsto_const_nhds (x := v))
  have lift := algebraic_inverse (L := L) E C (A.trivial_goodParameters C good)
  filter_upwards [lim.eventually hts,(ts.comp lim).eventually lift, (ts.comp lim).eventually hW] with n he hl hw
  change E.ambientCoord C (s ((p : L)^n • v)) = _ at he
  obtain ⟨y,hy⟩ := hl (by
    intro i
    change E.ambientCoord C (s ((p : L)^n • v)) i ∈ _
    rw [he]
    refine ⟨(p : k)^n * (Pi.single j (1 : k) : Fin d → k) i,?_⟩
    by_cases hij : i = j <;> simp [v,Pi.single_apply,hij])
  refine ⟨y,?_,?_⟩
  · change restrictPoints E.total (fieldPointArrow k L) y ∈ W
    rw [hy]
    exact hw
  exact (E.ambientCoord_extend C y (L := L)).symm.trans
    ((congrArg (E.ambientCoord C) hy).trans he)

theorem sigma_zero_neighborhood (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra k L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (X Y : AbelianVariety k) (u : X.variety ⟶ Y.variety) [IsMonHom u]
    {d : ℕ} (D : Y.parameters (Fin d)) (good : Y.goodParameters D) :
    ∃ W ∈ 𝓝 (0 : X.pointsOver L), ∀ x : X.points,
      restrictPoints X.variety (fieldPointArrow k L) x ∈ W →
      Y.parameterValues (L := L) D (mapPoints X Y u x) = 0 → mapPoints X Y u x = 0 := by
  let f : X.pointsOver L → Y.pointsOver L :=
    fun z => Additive.ofMul (z.toMul ≫ u)
  have cf : Continuous f := fieldPoint_map_continuous L u
  have f0 : f 0 = 0 := congrArg Additive.ofMul (MonObj.one_comp (X := Over.mk (fieldSpecMap k L)) u)
  have tf : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [f0] using cf.tendsto 0
  obtain ⟨_,ultra,_,_⟩ := local_norm p L
  obtain ⟨s,_,hs0,hst,_,_,_⟩ := ambientInverse p Y.trivialExtension D ultra (Y.trivial_goodParameters D good)
  refine ⟨{z | s (Y.trivialExtension.ambientCoord D (f z)) = f z},tf.eventually hst,?_⟩
  intro x hx hz
  have eq : f (restrictPoints X.variety (fieldPointArrow k L) x) =
      restrictPoints Y.variety (fieldPointArrow k L) (mapPoints X Y u x) :=
    congrArg Additive.ofMul (Category.assoc (fieldPointArrow k L) x.toMul u)
  change s (Y.trivialExtension.ambientCoord D (f (restrictPoints X.variety (fieldPointArrow k L) x))) =
    f (restrictPoints X.variety (fieldPointArrow k L) x) at hx
  have val := Y.trivialExtension.ambientCoord_extend D (mapPoints X Y u x) (L := L)
  rw [eq] at hx
  apply fieldPoints_injective k L Y.variety
  rw [map_zero,← hx]
  exact (congrArg s (val.trans hz)).trans hs0

end Q484.Curve

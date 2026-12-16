import Q484.Curve.StollChartDimension
import Q484.Geometry.PullIndependent

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry Q484.Local Q484.Rank Q484.Spread Module
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

theorem sigma_complete (L : Type) [NontriviallyNormedField L] [CharZero L] [Algebra k L]
    (X Y : AbelianVariety k) (u : X.variety ⟶ Y.variety) [IsMonHom u]
    (sur : Function.Surjective (factorDifferential Y X u))
    {d : ℕ} (D : Y.parameters (Fin d)) (good : Y.goodParameters D) :
    ∃ (n : ℕ) (C : X.parameters (Fin n)) (j : Fin d ↪ Fin n),
      X.goodParameters C ∧ ∀ x : X.points, X.parameterValues (L := L) C x ≠ 0 →
      ∀ i, X.parameterValues (L := L) C x (j i) =
        Y.parameterValues (L := L) D (mapPoints X Y u x) i := by
  classical
  let he : X.origin ≫ u = Y.origin := MonObj.one_comp (X := fieldSource k) u
  let B := D.pull u he
  have hb : ∀ i, B.evalK X.origin B.he i = 0 := by
    intro i
    have hh (x : fieldSource k ⟶ Y.variety) (hx : x = Y.origin)
        (hm : pointSupport Y.variety x ∈ D.U) : D.evalK x hm i = 0 := by
      subst x
      exact good.1 i
    exact (D.pull_evalK u he X.origin B.he i).trans (hh _ he _)
  have hg : LinearIndependent k (germDifferential X.variety X.origin ∘ B.germ) := by
    apply independent_of_surjective_coordinates
    have eq := subgroupLie_eq X Y u D
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr sur,Submodule.map_top,
      LinearMap.range_eq_top.mpr (show Function.Surjective (chartDerivative D) from good.2.2)] at eq
    exact LinearMap.range_eq_top.mp (show LinearMap.range (chartDerivative B) = ⊤ from eq)
  have := lieSpace_finite X.variety X.origin
  obtain ⟨s,fs,C,b,j,h,hc,hz,hd⟩ := completeRegularParameters X.variety X.origin B hb hg
  let e := Fintype.equivFin s
  let T : X.parameters (Fin (Fintype.card s)) := ⟨C.U,C.he,fun i => C.coord (e.symm i)⟩
  refine ⟨_,T,j.trans e.toEmbedding,⟨fun i => hz (e.symm i),?_⟩,?_⟩
  · have hfun : (fun v : lieSpace X.variety X.origin => fun i =>
        Lie.eval X.variety X.origin v (T.germ i)) = (fun v i => (b.reindex e) i v) := by
      funext v i
      rw [Basis.reindex_apply]
      exact congrArg (fun f : Dual k (lieSpace X.variety X.origin) => f v) (hd (e.symm i))
    rw [hfun]
    exact dual_coordinates_bijective (b.reindex e)
  · intro x hx i
    have hm : pointSupport X.variety x.toMul ∈ T.U := by
      by_contra hn
      exact hx (by rw [AbelianVariety.parameterValues,dite_eq_right hn])
    have hy : pointSupport Y.variety (mapPoints X Y u x).toMul ∈ D.U := h hm
    rw [AbelianVariety.parameterValues,dite_eq_left hm,AbelianVariety.parameterValues,dite_eq_left hy]
    apply congrArg (algebraMap k L)
    change sectionValue C.U (C.coord (e.symm (e (j i)))) x.toMul.left hm = _
    rw [e.symm_apply_apply,hc]
    exact (sectionValue_restrict X.variety x.toMul h (B.coord i) hm).trans
      (D.pull_evalK u he x.toMul (h hm) i)

end Q484.Curve

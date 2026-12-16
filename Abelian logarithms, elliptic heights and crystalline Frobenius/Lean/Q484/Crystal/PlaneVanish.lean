import Q484.Crystal.PlaneDiv
import Q484.Crystal.GraphEquality

namespace Q484.Crystal
open MvPolynomial Filter

theorem toMv_eval {k : Type*} [Field k] (z : Bool → k) (A : Polynomial k) :
    eval z (toMv A) = A.eval (z false) := by
  have h : (eval z).comp (toMv (B := k)) = Polynomial.evalRingHom (z false) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp
  exact DFunLike.congr_fun h A

theorem plane_dvd_cofinite {k : Type*} [Field k] [IsAlgClosed k] [Infinite k]
    (W : WeierstrassCurve k) [W.IsElliptic] (T : MvPolynomial Bool k)
    (vanish : ∀ᶠ z in cofinite, eval (affineCoords W.toAffine z) T = 0) :
    planeEquation W ∣ T := by
  let E := W.toAffine
  let : Infinite E.Point := infinite_affine_points E
  obtain ⟨A,D,S,h⟩ := plane_div W T
  suffices eq : A = 0 ∧ D = 0 by
    exact ⟨S,by simpa [eq.1,eq.2] using h⟩
  by_contra nz
  have ne : A ≠ 0 ∨ D ≠ 0 := by
    by_cases ha : A = 0
    · exact Or.inr (fun hd => nz ⟨ha,hd⟩)
    · exact Or.inl ha
  have bad := plane_finite_bad (affineOpen E) (affineCoords E) (affineCoords_inj E)
    _ _ A D (affineLinear_degree E) (affineCubic_degree E) ne (affineCoords_curve E)
  have good : ∀ᶠ z in cofinite, z ∈ affineOpen E := affineOpen_finite E
  have avoid : ∀ᶠ z in cofinite, ¬ (z ∈ affineOpen E ∧ A.eval (affineCoords E z false) + D.eval (affineCoords E z false) * affineCoords E z true = 0) := by
    change Set.Finite {z | ¬ ¬ (z ∈ affineOpen E ∧ A.eval (affineCoords E z false) + D.eval (affineCoords E z false) * affineCoords E z true = 0)}
    simpa only [not_not] using bad
  obtain ⟨z,hz,ht,hn⟩ := (good.and (vanish.and avoid)).exists
  apply hn
  refine ⟨hz,?_⟩
  have he : eval (affineCoords E z) (planeEquation W) = 0 := by
    cases z with
    | zero => exact (hz rfl).elim
    | some x y hp =>
      have hh := hp.1
      rw [WeierstrassCurve.Affine.equation_iff] at hh
      simp only [planeEquation,planeCleared,map_sub,map_mul,map_add,map_pow,eval_C,
        eval_X,one_pow,mul_one]
      exact sub_eq_zero.mpr hh
  change eval (affineCoords E z) T = 0 at ht
  rw [h,map_add,map_add,map_mul,map_mul,he,zero_mul,add_zero,toMv_eval,toMv_eval,eval_X] at ht
  exact ht

end Q484.Crystal


import Q484.Curve.StollKillImage
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Spread Q484.Local Matrix
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {k K : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K]
    {n : ℕ}

private theorem stoll_chart_matrix {d : ℕ} (A Y : AbelianVariety k)
    (π : A.variety ⟶ Y.variety) [IsMonHom π] (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (D : Y.parameters (Fin n)) (v : lieSpace A.variety A.origin) :
    (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
      (D.pull π (MonObj.one_comp (X := fieldSource k) π))) *ᵥ (lieParameterEquiv A C good v) =
      chartDerivative D (factorDifferential Y A π v) := by
  let M := A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
      (D.pull π (MonObj.one_comp (X := fieldSource k) π))
  have he : M = LinearMap.toMatrix' ((chartDerivative D).comp
      ((factorDifferential Y A π).comp (lieParameterEquiv A C good).symm.toLinearMap)) := by
    ext r j
    let v := A.trivialExtension.coordinateVector C (A.trivial_goodParameters C good) j
    have hj : (lieParameterEquiv A C good).symm (Pi.single j 1) = v := by
      apply (lieParameterEquiv A C good).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (A.trivialExtension.coordinateVector_spec C (A.trivial_goodParameters C good) j).symm
    obtain ⟨w,hw,hc⟩ := mono_push A Y π D v
    have hw' : factorDifferential Y A π v = w := tangentPoint_injective
      ((TraceTangent.projected_exists Y.variety A.variety Y.origin A.origin π
        (MonObj.one_comp (X := fieldSource k) π) v).choose_spec.trans hw.symm)
    change chartDerivative (D.pull π (MonObj.one_comp (X := fieldSource k) π)) v r =
      chartDerivative D (factorDifferential Y A π ((lieParameterEquiv A C good).symm (Pi.single j 1))) r
    rw [hj,hw',hc]
  change Matrix.toLin' M (lieParameterEquiv A C good v) = _
  rw [he,Matrix.toLin'_toMatrix']
  change chartDerivative D (factorDifferential Y A π
    ((lieParameterEquiv A C good).symm (lieParameterEquiv A C good v))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem stoll_diff_eq (A B : AbelianVariety k) {f g : A.variety ⟶ B.variety}
    [IsMonHom f] [IsMonHom g] (h : f = g) :
    factorDifferential B A f = factorDifferential B A g := by subst g; rfl
theorem stoll_vertical_residual {A : AbelianVariety k} {r : ℕ} {g : Fin r → A.points}
    (D : A.parameters (Fin n)) (F : FamilyGeometry A g)
    (a : A.points) (R : FamilyGeometry A (fun j : Option (Fin r) => j.elim a g))
    (u : R.B.variety ⟶ F.B.variety) [IsMonHom u]
    (coord : ∀ j, u ≫ F.f ≫ F.π j = R.f ≫ R.π (some j))
    (d : R.B.variety ⟶ R.B.variety) [IsMonHom d] (zero : d ≫ u = 1) :
    ∀ w ∈ subgroupLie R.B A (d ≫ R.f ≫ R.π none) D,
      ((0 : Fin F.d → k),w) ∈ stollAugmentedSpace D F a R := by
  rw [subgroupLie_eq]
  rintro _ ⟨v,rfl⟩
  let z := factorDifferential R.B R.B d v
  have hz : factorDifferential F.B R.B u z = 0 := by
    change ((factorDifferential F.B R.B u).comp (factorDifferential R.B R.B d)) v = 0
    have inst : IsMonHom (1 : R.B.variety ⟶ F.B.variety) := zero ▸ (inferInstance : IsMonHom (d ≫ u))
    rw [← factorDifferential_comp,stoll_diff_eq R.B F.B zero,factorDifferential_zero,LinearMap.zero_apply]
  refine ⟨lieParameterEquiv R.B R.C R.good z,Prod.ext ?_ ?_⟩
  · funext ij
    change (R.B.trivialExtension.coordinateMatrix R.C (R.B.trivial_goodParameters R.C R.good)
        (D.pull (R.f ≫ R.π (some ij.2)) (MonObj.one_comp (X := fieldSource k) _)) *ᵥ
        (lieParameterEquiv R.B R.C R.good z)) ij.1 =
      ((Matrix.of fun ij s => F.columns D s ij).mulVecLin 0) ij
    rw [map_zero,stoll_chart_matrix,← stoll_diff_eq R.B A (coord ij.2),factorDifferential_comp,LinearMap.comp_apply,hz,map_zero,map_zero]
    rfl
  · change (R.B.trivialExtension.coordinateMatrix R.C (R.B.trivial_goodParameters R.C R.good)
        (D.pull (R.f ≫ R.π none) (MonObj.one_comp (X := fieldSource k) _)) *ᵥ
        (lieParameterEquiv R.B R.C R.good z)) =
      chartDerivative D (factorDifferential A R.B (d ≫ R.f ≫ R.π none) v)
    rw [stoll_chart_matrix,factorDifferential_comp R.B R.B A d]
    rfl

end Q484.Curve


import Q484.Rank.TangentMono

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Spread Q484.Local
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] (B A P : AbelianVariety K)
    (f : B.variety ⟶ P.variety) [IsMonHom f] [Mono f.left]
    {J : Type} (π : J → (P.variety ⟶ A.variety)) [∀ j, IsMonHom (π j)]
    (h : IsLimit (Fan.mk (f := fun _ : J => A.variety) P.variety π))
    {d n : ℕ} (C : B.parameters (Fin d)) (hC : B.goodParameters C)
    (D : A.parameters (Fin n)) (hD : A.goodParameters D)

include h hD in
theorem tupleMono_rank [Fintype J] :
    (Matrix.of (fun (ij : Fin n × J) (s : Fin d) =>
      B.trivialExtension.coordinateMatrix C (B.trivial_goodParameters C hC)
        (D.pull (f ≫ π ij.2) (MonObj.one_comp (X := fieldSource K) (f ≫ π ij.2))) ij.1 s)).rank = d := by
  let e := LinearEquiv.ofBijective (chartDerivative C) hC.2
  let U := fun j => chartDerivative
    (D.pull (f ≫ π j) (MonObj.one_comp (X := fieldSource K) (f ≫ π j)))
  let T : (Fin d → K) →ₗ[K] (Fin n × J → K) := LinearMap.pi fun ij =>
    (LinearMap.proj ij.1).comp ((U ij.2).comp e.symm.toLinearMap)
  have hi : Function.Injective T := by
    intro x y hxy
    apply e.symm.injective
    apply tangentPoint_injective
    apply (cancel_mono f.left).mp
    let Z := Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)))
    let q : (Fin d → K) → (Z ⟶ B.variety) := fun a =>
      Over.homMk (tangentPoint (e.symm a)) (tangentPoint_base (e.symm a))
    suffices H : q x ≫ f = q y ≫ f from congrArg (fun g : Z ⟶ P.variety => g.left) H
    apply Fan.IsLimit.hom_ext h
    intro j
    apply Over.OverMorphism.ext
    change (tangentPoint (e.symm x) ≫ f.left) ≫ (π j).left =
      (tangentPoint (e.symm y) ≫ f.left) ≫ (π j).left
    rw [Category.assoc, Category.assoc]
    obtain ⟨v, hv, hv'⟩ := mono_push B A (f ≫ π j) D (e.symm x)
    obtain ⟨w, hw, hw'⟩ := mono_push B A (f ≫ π j) D (e.symm y)
    have hU : U j (e.symm x) = U j (e.symm y) := funext fun i => congrFun hxy (i, j)
    have he : v = w := hD.2.1 (hv'.trans (hU.trans hw'.symm))
    exact hv.symm.trans ((congrArg tangentPoint he).trans hw)
  have he : (Matrix.of (fun (ij : Fin n × J) (s : Fin d) =>
      B.trivialExtension.coordinateMatrix C (B.trivial_goodParameters C hC)
        (D.pull (f ≫ π ij.2) (MonObj.one_comp (X := fieldSource K) (f ≫ π ij.2))) ij.1 s)) =
      LinearMap.toMatrix' T := by
    ext ij s
    have hs : B.trivialExtension.coordinateVector C (B.trivial_goodParameters C hC) s =
        e.symm (Pi.single s 1) := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact B.trivialExtension.coordinateVector_spec C (B.trivial_goodParameters C hC) s
    simp only [Matrix.of_apply]
    unfold VectorExtension.coordinateMatrix
    rw [hs]
    rfl
  rw [he]
  have hm : Function.Injective (LinearMap.toMatrix' T).mulVec := by
    intro x y hxy
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at hxy
    exact hi hxy
  change Module.finrank K (LinearMap.range (LinearMap.toMatrix' T).mulVecLin) = d
  rw [LinearMap.finrank_range_of_inj hm]
  simp

end
end Q484.Rank

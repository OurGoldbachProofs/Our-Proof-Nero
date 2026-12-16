import Q484.Curve.QuotientEvaluation
import Q484.Rank.TangentMono
import Q484.Rank.ExtensionDerivative

namespace Q484.Curve
open Q484.Geometry Q484.Rank Q484.Local Q484.Spread CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] {a b : ℕ}

theorem quotient_kernel_extend (M : Matrix (Fin b) (Fin a) K)
    (S : Submodule L (Fin a → L))
    (h : ∀ x, Matrix.toLin' M x = 0 → algebraMap K L ∘ x ∈ S) :
    LinearMap.ker (Matrix.toLin' (M.map (algebraMap K L))) ≤ S := by
  classical
  intro x hx
  let U := Submodule.span K (Set.range x)
  let : FiniteDimensional K U := FiniteDimensional.span_of_finite K (Set.finite_range x)
  let e := Module.finBasis K U
  let z : Fin a → U := fun j => ⟨x j,Submodule.subset_span (Set.mem_range_self j)⟩
  have hz (i : Fin b) : ∑ j, M i j • z j = 0 := by
    apply Subtype.ext
    change U.subtype (∑ j, M i j • z j) = 0
    rw [map_sum]
    simp only [map_smul, Algebra.smul_def]
    exact congrFun (LinearMap.mem_ker.mp hx) i
  have hm (r : Fin (Module.finrank K U)) :
      algebraMap K L ∘ (fun j => e.repr (z j) r) ∈ S := by
    apply h
    funext i
    have he := congrArg (fun w => e.repr w r) (hz i)
    simpa [Matrix.toLin'_apply,Matrix.mulVec,dotProduct] using he
  have he : x = ∑ r, (e r).val • (algebraMap K L ∘ (fun j => e.repr (z j) r)) := by
    funext j
    have eq := congrArg U.subtype (e.sum_repr (z j))
    rw [map_sum] at eq
    simpa [Pi.smul_apply,Finset.sum_apply,Algebra.smul_def,mul_comm,z] using eq.symm
  rw [he]
  exact S.sum_mem (fun r _ => S.smul_mem _ (hm r))

set_option maxHeartbeats 1200000 in
theorem quotient_kernel_span (H A Q : AbelianVariety K)
    (i : H.variety ⟶ A.variety) [IsMonHom i] [Mono i.left]
    (q : A.variety ⟶ Q.variety) [IsMonHom q]
    (pb : IsPullback i.left H.variety.hom q.left Q.origin.left)
    (C : A.parameters (Fin a)) (hc : A.goodParameters C)
    (E : Q.parameters (Fin b)) (he : Q.goodParameters E)
    (S : Submodule L (Fin a → L))
    (sub : ∀ w : lieSpace H.variety H.origin,
      algebraMap K L ∘ chartDerivative (C.pull i (MonObj.one_comp (X := fieldSource K) i)) w ∈ S) :
    LinearMap.ker (Matrix.toLin' ((A.trivialExtension.coordinateMatrix C
      (A.trivial_goodParameters C hc) (E.pull q (MonObj.one_comp (X := fieldSource K) q))).map
      (algebraMap K L))) ≤ S := by
  apply quotient_kernel_extend
  intro x hx
  let e := LinearEquiv.ofBijective (chartDerivative C) hc.2
  let T := (chartDerivative (E.pull q (MonObj.one_comp (X := fieldSource K) q))).comp
    e.symm.toLinearMap
  have hM : A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C hc)
      (E.pull q (MonObj.one_comp (X := fieldSource K) q)) = LinearMap.toMatrix' T := by
    ext r j
    have hj : A.trivialExtension.coordinateVector C (A.trivial_goodParameters C hc) j =
        e.symm (Pi.single j 1) := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact A.trivialExtension.coordinateVector_spec C (A.trivial_goodParameters C hc) j
    unfold VectorExtension.coordinateMatrix
    rw [hj]
    rfl
  rw [hM,Matrix.toLin'_toMatrix'] at hx
  obtain ⟨v,hv,hc'⟩ := mono_push A Q q E (e.symm x)
  have hzero : v = 0 := he.2.1 (hc'.trans (hx.trans (map_zero (chartDerivative E)).symm))
  rw [hzero,tangentPoint_zero_vector] at hv
  let t := pb.lift (tangentPoint (e.symm x))
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K))) hv.symm
  have ht : t ≫ i.left = tangentPoint (e.symm x) := pb.lift_fst _ _ _
  have ht0 : dualZeroSection K ≫ t = H.origin.left := by
    apply (cancel_mono i.left).mp
    rw [Category.assoc,ht,tangentPoint_zero]
    exact congrArg (fun f : fieldSource K ⟶ A.variety => f.left)
      (show H.origin ≫ i = A.origin from MonObj.one_comp (X := fieldSource K) i) |>.symm
  obtain ⟨w,hw⟩ := tangentPoint_exists (A := H.variety) (e := H.origin) t ht0 (pb.lift_snd _ _ _)
  obtain ⟨u,hu,hc''⟩ := mono_push H A i C w
  rw [hw,ht] at hu
  have hu' := tangentPoint_injective hu
  rw [hu'] at hc''
  have hs := sub w
  rw [← hc''] at hs
  change algebraMap K L ∘ e (e.symm x) ∈ S at hs
  rwa [e.apply_symm_apply] at hs

end
end Q484.Curve



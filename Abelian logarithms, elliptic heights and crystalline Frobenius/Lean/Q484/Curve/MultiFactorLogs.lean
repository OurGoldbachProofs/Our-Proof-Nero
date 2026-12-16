import Q484.Rank.FamilyGeometry
import Q484.Rank.TangentMono
import Q484.Rank.MatrixSplit

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Spread Q484.Local Q484.Rank
open scoped Classical CategoryTheory.MonObj
noncomputable section

variable {K J : Type} [Field K] (A : J → AbelianVariety K) (P : AbelianVariety K)
    (π : ∀ j, P.variety ⟶ (A j).variety) [∀ j, IsMonHom (π j)]
    (h : IsLimit (Fan.mk (f := fun j => (A j).variety) P.variety π))

include h in
theorem mixedTangentLift (v : ∀ j, lieSpace (A j).variety (A j).origin) :
    ∃ w : lieSpace P.variety P.origin, ∀ j, tangentPoint w ≫ (π j).left = tangentPoint (v j) := by
  let T := Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)))
  let z : fieldSource K ⟶ T := Over.homMk (dualZeroSection K) (by
    change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)) = 𝟙 (Spec (.of K))
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl)
  let u : ∀ j, T ⟶ (A j).variety := fun j =>
    Over.homMk (tangentPoint (v j)) (tangentPoint_base (v j))
  let w : T ⟶ P.variety := Fan.IsLimit.lift h u
  have hw : ∀ j, w ≫ π j = u j := fun j => Fan.IsLimit.fac h u j
  have hz : z ≫ w = P.origin := by
    apply Fan.IsLimit.hom_ext h
    intro j
    change (z ≫ w) ≫ π j = P.origin ≫ π j
    rw [Category.assoc, hw, show P.origin ≫ π j = (A j).origin from
      MonObj.one_comp (X := fieldSource K) (π j)]
    apply Over.OverMorphism.ext
    exact tangentPoint_zero (v j)
  obtain ⟨x,hx⟩ := tangentPoint_exists (A := P.variety) (e := P.origin) w.left
    (congrArg (fun f : fieldSource K ⟶ P.variety => f.left) hz) (Over.w w)
  refine ⟨x,fun j => ?_⟩
  rw [hx]
  exact congrArg (fun f : T ⟶ (A j).variety => f.left) (hw j)

include h in
set_option maxHeartbeats 1400000 in
theorem mixedLogs [Fintype J] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (main : allPlacesAbelianLogarithm) (p : ℕ) [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra K L] [NormedAlgebra ℚ_[p] L] (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {d : J → ℕ} (D : ∀ j, (A j).parameters (Fin (d j))) (hg : ∀ j, (A j).goodParameters (D j))
    (log : ∀ j, (A j).points →+ (Fin (d j) → L)) (hl : ∀ j, (A j).normalizedLog p (D j) (log j))
    (x : ∀ j, (A j).points) (y : P.points) (hy : P.cyclicDense y)
    (hf : ∀ j, y.toMul ≫ π j = (x j).toMul) :
    AlgebraicIndependent K (fun s : Σ j, Fin (d j) => log s.1 (x s.1) s.2) := by
  obtain ⟨n,C,hC⟩ := P.exists_goodParameters
  obtain ⟨l,hn,hi⟩ := main K p L hd P n C hC
  let e := LinearEquiv.ofBijective (chartDerivative C) hC.2
  let U := fun j => chartDerivative ((D j).pull (π j) (MonObj.one_comp (X := fieldSource K) (π j)))
  let T : (Fin n → K) →ₗ[K] ((Σ j, Fin (d j)) → K) := LinearMap.pi fun s =>
    (LinearMap.proj s.2).comp ((U s.1).comp e.symm.toLinearMap)
  have hs : Function.Surjective T := by
    intro b
    choose v hv using fun j => (hg j).2.2 (fun i => b ⟨j,i⟩)
    obtain ⟨w,hw⟩ := mixedTangentLift A P π h v
    refine ⟨e w,?_⟩
    funext s
    change U s.1 (e.symm (e w)) s.2 = _
    rw [e.symm_apply_apply]
    obtain ⟨a,ha,ha'⟩ := mono_push P (A s.1) (π s.1) (D s.1) w
    have he : a = v s.1 := tangentPoint_injective (ha.trans (hw s.1))
    subst a
    exact congrFun (ha'.symm.trans (hv s.1)) s.2
  let M := LinearMap.toMatrix' T
  have hM : Function.Surjective M.mulVecLin := by
    intro b
    obtain ⟨v,rfl⟩ := hs b
    exact ⟨v,LinearMap.toMatrix'_mulVec T v⟩
  obtain ⟨N,hN⟩ := matrixRightInverse M (Matrix.mulVec_surjective_iff_rank_eq_card.mp hM)
  have he : (fun s : Σ j, Fin (d j) => log s.1 (x s.1) s.2) =
      fun s => ∑ k, algebraMap K L (M s k) * l y k := by
    funext s
    have hn' := P.trivialExtension.normalizedLog_natural C (P.trivial_goodParameters C hC)
      (A s.1).trivialExtension (π s.1) (D s.1) ((A s.1).trivial_goodParameters _ (hg s.1))
      p l hn (log s.1) (hl s.1) y
    have hp : P.trivialExtension.pointMap (A s.1).trivialExtension (π s.1) y = x s.1 :=
      congrArg Additive.ofMul (hf s.1)
    rw [hp] at hn'
    rw [hn']
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : P.trivialExtension.coordinateVector C (P.trivial_goodParameters C hC) k =
        e.symm (Pi.single k 1) := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact P.trivialExtension.coordinateVector_spec C (P.trivial_goodParameters C hC) k
    unfold VectorExtension.coordinateMatrix
    rw [hk]
    rfl
  rw [he]
  exact linear_generic M N hN _ (hi y hy)

end
end Q484.Curve

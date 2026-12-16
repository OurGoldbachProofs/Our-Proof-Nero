import Q484.Geometry.GlobalCover
import Q484.Geometry.LogAbelian
import Q484.Rank.PolarKernel
import Q484.Rank.TangentMono
import Q484.Curve.DifferentialRing

namespace Q484.Curve
open Q484.Geometry Q484.Rank Q484.Local Q484.Spread CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

variable {k : Type} [Field k] (H A : AbelianVariety k)
    (i : H.variety ⟶ A.variety) [IsMonHom i] {d : ℕ} (C : A.parameters (Fin d))

def subgroupPoints : AddSubgroup A.points := (mapPoints H A i).range

def subgroupLie : Submodule k (Fin d → k) :=
  LinearMap.range (chartDerivative (C.pull i (MonObj.one_comp (X := fieldSource k) i)))

theorem subgroupLie_eq :
    subgroupLie H A i C = LinearMap.range ((chartDerivative C).comp (factorDifferential A H i)) := by
  unfold subgroupLie
  congr 1
  apply LinearMap.ext
  intro v
  obtain ⟨w,hw,he⟩ := mono_push H A i C v
  have ht : tangentPoint (factorDifferential A H i v) = tangentPoint v ≫ i.left :=
    (TraceTangent.projected_exists A.variety H.variety A.origin H.origin i
      (MonObj.one_comp (X := fieldSource k) i) v).choose_spec
  rw [LinearMap.comp_apply, show factorDifferential A H i v = w from
    tangentPoint_injective (ht.trans hw.symm), he]

theorem subgroup_add (J : AbelianVariety k) (j : J.variety ⟶ A.variety) [IsMonHom j]
    (S : AbelianVariety k) (s : S.variety ⟶ A.variety) [IsMonHom s]
    (u : H.variety ⟶ S.variety) (v : J.variety ⟶ S.variety) [IsMonHom u] [IsMonHom v]
    (hu : u ≫ s = i) (hv : v ≫ s = j)
    (cover : LinearMap.range (factorDifferential S H u) ⊔
      LinearMap.range (factorDifferential S J v) = ⊤) :
    subgroupLie S A s C = subgroupLie H A i C ⊔ subgroupLie J A j C ∧
      subgroupPoints H A i ≤ subgroupPoints S A s ∧
      subgroupPoints J A j ≤ subgroupPoints S A s := by
  subst i
  subst j
  refine ⟨?_, ?_, ?_⟩
  · have he := congrArg (Submodule.map ((chartDerivative C).comp (factorDifferential A S s))) cover
    rw [Submodule.map_sup, ← LinearMap.range_comp, ← LinearMap.range_comp,
      Submodule.map_top] at he
    rw [subgroupLie_eq, subgroupLie_eq, subgroupLie_eq, factorDifferential_comp,
      factorDifferential_comp]
    exact he.symm
  · rintro _ ⟨x,rfl⟩
    refine ⟨mapPoints H S u x, ?_⟩
    apply Additive.toMul.injective
    exact Category.assoc x.toMul u s
  · rintro _ ⟨x,rfl⟩
    refine ⟨mapPoints J S v x, ?_⟩
    apply Additive.toMul.injective
    exact Category.assoc x.toMul v s

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K]

set_option maxHeartbeats 1200000 in
theorem subgroup_tangent (good : A.goodParameters C) (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] (L : A.points →+ (Fin d → K)) (hn : A.normalizedLog p C L)
    (a : A.points) (ha : a ∈ subgroupPoints H A i) :
    L a ∈ Submodule.span K ((fun v : Fin d → k => algebraMap k K ∘ v) ''
      (subgroupLie H A i C : Set (Fin d → k))) := by
  obtain ⟨y,rfl⟩ := ha
  obtain ⟨b,D,hD⟩ := H.exists_goodParameters
  obtain ⟨l,hl,_⟩ := H.exists_unique_normalizedLog (L := K) p D hD
  change L (Additive.ofMul (y.toMul ≫ i)) ∈ _
  rw [H.normalizedLog_natural A i D hD C good p l hl L hn y]
  let M := H.trivialExtension.coordinateMatrix D (H.trivial_goodParameters D hD)
    (C.pull i (MonObj.one_comp (X := fieldSource k) i))
  have he : Matrix.toLin' (M.map (algebraMap k K)) (l y) =
      ∑ j, l y j • (algebraMap k K ∘ (fun r => M r j)) := by
    funext r
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Pi.smul_apply, Function.comp_apply, Matrix.map_apply, smul_eq_mul, mul_comm]
  rw [he]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨(fun r => M r j), ⟨H.trivialExtension.coordinateVector D
    (H.trivial_goodParameters D hD) j, rfl⟩, rfl⟩

end
end Q484.Curve



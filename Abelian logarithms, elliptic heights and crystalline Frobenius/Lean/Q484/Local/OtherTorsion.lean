import Q484.Projection.GGKBound

open CategoryTheory AlgebraicGeometry NumberField Q484.Geometry Q484.AddChange
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.Local

set_option backward.isDefEq.respectTransparency false

theorem otherTorsion {K I : Type} [Field K] [NumberField K] [Fintype I]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (hggk : GGKComparison (K := K) A) :
    ∃ H : ℝ, 0 ≤ H ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (N : ℕ), 0 < N →
      ∀ T : A.pointsOver F, N • T = 0 →
      ∀ (l : I) (hy : T.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K l),
        jointEnvelope (K := F) (fun z => ∃ j, pivotRatios e l T hy j = z) H := by
  obtain ⟨h,H,hH,hprop⟩ := silvermanHeight_of_ggk hggk e he
  refine ⟨H,hH,?_⟩
  intro F _ _ _ N hN T hT l hy
  obtain ⟨_,hm,_,hcomp⟩ := hprop F
  have hz := hm 0 T
  simp only [zero_smul, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at hz
  have hmul := hm N T
  rw [hT,hz] at hmul
  have ht := (mul_eq_zero.mp hmul.symm).resolve_left (by positivity)
  let x := pivotRatios e l T hy
  have hb : affineHeight x ≤ H := by
    simpa only [ht,zero_add] using hcomp T l hy
  refine ⟨fun v => logSize x v.1,fun v => logSize x v.1,
    fun v => logSize_nonneg x v.1,fun v => logSize_nonneg x v.1,?_,?_,
    fun r => (cost_le_affineHeight x r).trans hb⟩
  · rintro v _ ⟨j,rfl⟩
    exact (le_size x v.1 j).trans (Real.exp_log (zero_lt_one.trans_le (one_le_size x v.1))).symm.le
  · rintro v _ ⟨j,rfl⟩
    rw [InfinitePlace.norm_embedding_eq]
    exact (le_size x v.1 j).trans (Real.exp_log (zero_lt_one.trans_le (one_le_size x v.1))).symm.le

end Q484.Local

import Q484.Readout.PeriodChoices
import Q484.Geometry.Lift
import Q484.Mixed.VectorKernel

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry

variable {K : Type} [Field K] (Ω : Type) [Field Ω]
  [Algebra K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
  {A : AbelianVariety K} (E : VectorExtension A)

theorem complexTower_injective :
    Function.Injective (towerPoints K Ω ℂ E.total) :=
  towerPoints_injective K Ω ℂ E.total

theorem complexTower_extend (P : E.points) :
    towerPoints K Ω ℂ E.total (restrictPoints E.total (fieldPointArrow K Ω) P) =
      restrictPoints E.total (fieldPointArrow K ℂ) P := by
  have h : towerArrow K Ω ℂ ≫ fieldPointArrow K Ω = fieldPointArrow K ℂ := by
    apply Over.OverMorphism.ext
    exact Over.w (towerArrow K Ω ℂ)
  change Additive.ofMul (towerArrow K Ω ℂ ≫ fieldPointArrow K Ω ≫ P.toMul) =
    Additive.ofMul (fieldPointArrow K ℂ ≫ P.toMul)
  rw [← Category.assoc, h]

omit [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] in
/-- Correct a geometric lift by dividing its N-multiple in the vector kernel. -/
theorem vector_torsion_lift [IsAlgClosed Ω] [CharZero Ω] {N : ℕ} (hN : N ≠ 0)
    (a : A.pointsOver Ω) (ha : N • a = 0) :
    ∃ b : fieldRows E.total Ω, N • b = 0 ∧
      E.project (Over.mk (fieldSpecMap K Ω)) b = a := by
  let T := Over.mk (fieldSpecMap K Ω)
  obtain ⟨b, hb⟩ := E.project_surjective (fieldSpecMap K Ω) a
  have hm : N • b ∈ (E.kernel T).range := by
    rw [← E.project_kernel, AddMonoidHom.mem_ker, map_nsmul]
    exact (congrArg (N • ·) hb).trans ha
  obtain ⟨v, hv⟩ := hm
  let e := Scheme.ΓSpecIso (.of Ω)
  let w : Fin E.degree → Γ(T.left, ⊤) :=
    fun i => e.inv.hom ((e.hom.hom (v i) : Ω) / (N : Ω))
  have hw : N • w = v := by
    funext i
    change N • e.inv.hom ((e.hom.hom (v i) : Ω) / (N : Ω)) = v i
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]
    exact ConcreteCategory.congr_hom e.hom_inv_id (v i)
  have hk : E.project T (E.kernel T w) = 0 := by
    rw [← AddMonoidHom.mem_ker, E.project_kernel]
    exact ⟨w, rfl⟩
  refine ⟨b - E.kernel T w, ?_, ?_⟩
  · rw [smul_sub, ← map_nsmul, hw, hv, sub_self]
  · rw [map_sub, hk, sub_zero]
    exact hb

theorem complexTower_torsion [IsAlgClosed Ω] [CharZero Ω] {N : ℕ} (hN : N ≠ 0)
    (desc : ∀ a : A.pointsOver ℂ, N • a = 0 →
      ∃ b : A.pointsOver Ω, towerPoints K Ω ℂ A.variety b = a) :
    ∀ c : fieldRows E.total ℂ, N • c = 0 →
      ∃ b, towerPoints K Ω ℂ E.total b = c := by
  intro c hc
  obtain ⟨a, ha⟩ := desc (E.project (Over.mk (fieldSpecMap K ℂ)) c)
    (by rw [← map_nsmul, hc, map_zero])
  have h : N • a = 0 := by
    apply towerPoints_injective K Ω ℂ A.variety
    rw [map_nsmul, ha, ← map_nsmul, hc, map_zero, map_zero]
  obtain ⟨b, hb, hp⟩ := vector_torsion_lift Ω E hN a h
  refine ⟨b, Q484.Mixed.vector_project_injective E hN ?_ ?_⟩
  · rw [← map_nsmul, hb, map_zero, hc]
  · rw [← ha, ← hp]
    exact congrArg Additive.ofMul
      (Category.assoc (towerArrow K Ω ℂ) b.toMul E.projection)

end Q484.Readout

import Q484.Geometry.GlobalCover
import Q484.Main.Recovery

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
open Q484.Geometry MvPolynomial
attribute [local instance] VectorExtension.ambientTopology AbelianVariety.ambientTopology

variable {K L : Type} [Field K] [NumberField K] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
set_option maxHeartbeats 1700000

theorem number_field_small (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
    {n : ℕ} (c : E.parameters (Fin n)) (good : E.goodParameters c)
    (R : E.points) (W : Set (E.ambientPoints L)) (hw : W ∈ 𝓝 0) :
    ∃ a : ℕ, 0 < a ∧ restrictPoints E.total (fieldPointArrow K L) (a • R) ∈ W := by
  let _ := E.ambientTopologicalAddGroup L
  let _ := A.ambientTopologicalAddGroup L
  obtain ⟨H,ho,hs⟩ := E.regular_open_subgroup_basis p L c good W hw
  obtain ⟨_,_,hc,_⟩ := local_norm p L
  obtain ⟨B,hB,hx⟩ := A.compact_tower_extend (numberLocal_continuous p K L)
    (E.project (fieldSource K) R)
  have h : ∃ a : ℕ, 0 < a ∧ a • restrictPoints E.total (fieldPointArrow K L) R ∈ H := by
    refine projected_orbit_positive_multiple p (Fact.out : p.Prime).pos hc (E.ambientKernel L)
      (E.ambientKernel_continuous L) (E.project (Over.mk (fieldSpecMap K L)))
      (E.project_ker_le_ambientKernel L) (E.isOpenMap_project p L) H ho _ B hB ?_
    intro m
    change m • Additive.ofMul ((fieldPointArrow K L ≫ R.toMul) ≫ E.projection) ∈ B
    rw [Category.assoc]
    exact B.nsmul_mem hx m
  obtain ⟨a,ha,hr⟩ := h
  exact ⟨a,ha,by rw [map_nsmul]; exact hs hr⟩

/-- The neighbourhood may be chosen after the auxiliary chart. The new
relation and the small marked point are both fixed before any levels. -/
theorem small_relation (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
    {n : ℕ} (c : E.parameters (Fin n)) (good : E.goodParameters c)
    (l : E.points →+ (Fin n → L)) (R : E.points)
    (dense : ∀ a : ℕ, 0 < a → DenseRange (fun m : ℤ => pointSupport A.variety
      (m • E.project (fieldSource K) (a • R)).toMul))
    (f : MvPolynomial (Fin n) ℚ) (hf : f ≠ 0) (hz : aeval (l R) f = 0)
    (W : Set (E.ambientPoints L)) (hw : W ∈ 𝓝 0) :
    ∃ a : ℕ, 0 < a ∧ restrictPoints E.total (fieldPointArrow K L) (a • R) ∈ W ∧
      DenseRange (fun m : ℤ => pointSupport A.variety
        (m • E.project (fieldSource K) (a • R)).toMul) ∧
      ∃ g : MvPolynomial (Fin n) ℚ, g ≠ 0 ∧ aeval (l (a • R)) g = 0 := by
  obtain ⟨a,ha,hr⟩ := number_field_small E p c good R W hw
  refine ⟨a,ha,hr,dense a ha,?_⟩
  by_contra no
  have h : AlgebraicIndependent ℚ (l (a • R)) := algebraicIndependent_iff.mpr
    (fun g h => Classical.byContradiction fun hn => no ⟨g,hn,h⟩)
  have eq : l (a • R) = fun i => ((a : ℚ) : L) * l R i := by
    funext i
    simp [map_nsmul, nsmul_eq_mul]
  rw [eq] at h
  exact hf (algebraicIndependent_iff.mp (unscale (l R) a (Nat.cast_ne_zero.mpr ha.ne') h) f hz)

end Q484.Main

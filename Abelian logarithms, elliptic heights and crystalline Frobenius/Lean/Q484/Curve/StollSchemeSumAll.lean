import Q484.Curve.StollSchemeSumLie

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

abbrev StollSubgroups (A : AbelianVariety k) :=
  { U : AddSubgroup A.points // IsClosed (U : Set A.points) ∧ IsConnected (U : Set A.points) }

theorem stoll_scheme_all_subgroups_of_span (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra k L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fullLog : ∀ (S : AbelianVariety k) {n : ℕ} (D : S.parameters (Fin n)) (_ : S.goodParameters D)
      (log : S.points →+ (Fin n → L)), S.normalizedLog p D log → Submodule.span L (Set.range log) = ⊤)
    (A : AbelianVariety k) {d : ℕ} (C : A.parameters (Fin d)) :
    ∃ (H : StollSubgroups A → AbelianVariety k)
      (inc : ∀ i, (H i).variety ⟶ A.variety) (mon : ∀ i, IsMonHom (inc i)),
      letI := mon
      (∀ i, IsClosedImmersion (inc i).left) ∧
      (∀ i, subgroupPoints (H i) A (inc i) = i.val) ∧
      (∃ i, subgroupLie (H i) A (inc i) C = ⊥) ∧
      (∀ i j, ∃ t, subgroupLie (H t) A (inc t) C =
        subgroupLie (H i) A (inc i) C ⊔ subgroupLie (H j) A (inc j) C ∧
        subgroupPoints (H i) A (inc i) ≤ subgroupPoints (H t) A (inc t) ∧
        subgroupPoints (H j) A (inc j) ≤ subgroupPoints (H t) A (inc t)) := by
  have rep (i : StollSubgroups A) :
      ∃ (S : AbelianVariety k) (s : S.variety ⟶ A.variety) (_ : IsMonHom s),
        IsClosedImmersion s.left ∧ subgroupPoints S A s = i.val :=
    abelian_subgroup A i.val i.property.1 i.property.2
  choose H inc mon h using rep
  letI := mon
  letI closed : ∀ i, IsClosedImmersion (inc i).left := fun i => (h i).1
  refine ⟨H,inc,mon,closed,fun i => (h i).2,?_,?_⟩
  · letI := stoll_points_t1 A
    let o : StollSubgroups A := ⟨⊥,isClosed_singleton,isConnected_singleton⟩
    refine ⟨o,?_⟩
    have zero (x : (H o).points) : x = 0 := by
      have hx : mapPoints (H o) A (inc o) x ∈ subgroupPoints (H o) A (inc o) := ⟨x,rfl⟩
      rw [(h o).2] at hx
      change mapPoints (H o) A (inc o) x = 0 at hx
      rw [← map_zero (mapPoints (H o) A (inc o))] at hx
      apply Additive.toMul.injective
      apply Over.OverMorphism.ext
      apply (cancel_mono (inc o).left).mp
      exact congrArg (fun z : A.points => z.toMul.left) hx
    have : IsMonHom (1 : (H o).variety ⟶ (H o).variety) := by
      rw [CategoryTheory.Hom.one_def]
      infer_instance
    have cov := subgroup_cover_of_span L p (H o) (H o) (H o) 1 1 (fullLog (H o)) (fun x =>
      ⟨0,0,by rw [map_zero,add_zero,zero x]⟩)
    rw [factorDifferential_zero,sup_idem,LinearMap.range_zero] at cov
    rw [subgroupLie_eq,← Submodule.map_top,← cov,Submodule.map_bot]
  · apply stoll_scheme_sum_family L p fullLog A C H inc
    intro S s m cl
    letI := S.points_connected
    have im : IsClosed (subgroupPoints S A s : Set A.points) := by
      have e : (subgroupPoints S A s : Set A.points) = Set.range (stollCurvePoints S.variety A s) := by
        ext x
        constructor
        · rintro ⟨y,rfl⟩
          exact ⟨y.toMul,rfl⟩
        · rintro ⟨y,rfl⟩
          exact ⟨Additive.ofMul y,rfl⟩
      rw [e]
      exact stoll_points_closed S.variety A s
    have con : IsConnected (subgroupPoints S A s : Set A.points) :=
      isConnected_range (show Continuous (mapPoints S A s) from
        pointZariski_continuous S.variety A.variety s)
    exact ⟨⟨subgroupPoints S A s,im,con⟩,(h _).2⟩

end Q484.Curve



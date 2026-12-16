import Q484.Curve.StollSchemeSum
import Q484.Curve.SubgroupCover

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {k : Type} [Field k] [IsAlgClosed k]

private theorem stoll_sum_lift (A H S : AbelianVariety k)
    (i : H.variety ⟶ A.variety) (s : S.variety ⟶ A.variety)
    [IsMonHom i] [IsMonHom s] [IsClosedImmersion s.left]
    (incl : subgroupPoints H A i ≤ subgroupPoints S A s) :
    ∃ u : H.variety ⟶ S.variety, IsMonHom u ∧ u ≫ s = i := by
  letI := reduced_smooth_scheme H.variety.hom
  have lift (y : fieldSource k ⟶ H.variety) :
      ∃ x : fieldSource k ⟶ S.variety, x ≫ s = y ≫ i := by
    obtain ⟨x,hx⟩ := incl (show mapPoints H A i (Additive.ofMul y) ∈ subgroupPoints H A i from
      ⟨Additive.ofMul y,rfl⟩)
    exact ⟨x.toMul,congrArg Additive.toMul hx⟩
  obtain ⟨u,hu⟩ := closedLift s i lift
  refine ⟨u,?_,hu⟩
  apply isMonHom_of_additive
  intro T x y
  have cancel {a b : T ⟶ S.variety} (e : a ≫ s = b ≫ s) : a = b :=
    Over.OverMorphism.ext ((cancel_mono s.left).mp
      (congrArg (fun z : T ⟶ A.variety => z.left) e))
  apply cancel
  change ((x.toMul * y.toMul) ≫ u) ≫ s = ((x.toMul ≫ u) * (y.toMul ≫ u)) ≫ s
  rw [Category.assoc,hu,MonObj.mul_comp,MonObj.mul_comp,Category.assoc,Category.assoc,hu]

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

theorem stoll_scheme_sum_lie (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra k L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fullLog : ∀ (S : AbelianVariety k) {n : ℕ} (D : S.parameters (Fin n)) (_ : S.goodParameters D)
      (log : S.points →+ (Fin n → L)), S.normalizedLog p D log → Submodule.span L (Set.range log) = ⊤)
    (A H J S : AbelianVariety k) {d : ℕ} (C : A.parameters (Fin d))
    (i : H.variety ⟶ A.variety) (j : J.variety ⟶ A.variety) (s : S.variety ⟶ A.variety)
    [IsMonHom i] [IsMonHom j] [IsMonHom s] [IsClosedImmersion s.left]
    (eq : subgroupPoints S A s = subgroupPoints H A i ⊔ subgroupPoints J A j) :
    subgroupLie S A s C = subgroupLie H A i C ⊔ subgroupLie J A j C ∧
      subgroupPoints H A i ≤ subgroupPoints S A s ∧
      subgroupPoints J A j ≤ subgroupPoints S A s := by
  obtain ⟨u,mu,hu⟩ := stoll_sum_lift A H S i s (by rw [eq]; exact le_sup_left)
  obtain ⟨v,mv,hv⟩ := stoll_sum_lift A J S j s (by rw [eq]; exact le_sup_right)
  apply subgroup_add H A i C J j S s u v hu hv
  apply subgroup_cover_of_span L p H J S u v (fullLog S)
  intro x
  have hx : mapPoints S A s x ∈ subgroupPoints H A i ⊔ subgroupPoints J A j := by
    rw [← eq]
    exact ⟨x,rfl⟩
  obtain ⟨_,⟨y,rfl⟩,_,⟨z,rfl⟩,he⟩ := AddSubgroup.mem_sup.mp hx
  refine ⟨y,z,?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply (cancel_mono s.left).mp
  have e : ((y.toMul ≫ u) * (z.toMul ≫ v)) ≫ s = x.toMul ≫ s := by
    rw [MonObj.mul_comp,Category.assoc,Category.assoc,hu,hv]
    exact congrArg Additive.toMul he
  exact congrArg (fun a : fieldSource k ⟶ A.variety => a.left) e

theorem stoll_scheme_sum_family (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra k L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fullLog : ∀ (S : AbelianVariety k) {n : ℕ} (D : S.parameters (Fin n)) (_ : S.goodParameters D)
      (log : S.points →+ (Fin n → L)), S.normalizedLog p D log → Submodule.span L (Set.range log) = ⊤)
    (A : AbelianVariety k) {d : ℕ} (C : A.parameters (Fin d))
    {I : Type} (H : I → AbelianVariety k) (inc : ∀ i, (H i).variety ⟶ A.variety)
    [∀ i, IsMonHom (inc i)] [∀ i, IsClosedImmersion (inc i).left]
    (all : ∀ (S : AbelianVariety k) (s : S.variety ⟶ A.variety) [IsMonHom s]
      [IsClosedImmersion s.left], ∃ t, subgroupPoints (H t) A (inc t) = subgroupPoints S A s) :
    ∀ i j, ∃ t, subgroupLie (H t) A (inc t) C =
      subgroupLie (H i) A (inc i) C ⊔ subgroupLie (H j) A (inc j) C ∧
      subgroupPoints (H i) A (inc i) ≤ subgroupPoints (H t) A (inc t) ∧
      subgroupPoints (H j) A (inc j) ≤ subgroupPoints (H t) A (inc t) := by
  intro i j
  obtain ⟨S,s,mon,closed,eq⟩ := stoll_scheme_sum A (H i) (H j) (inc i) (inc j)
  obtain ⟨t,ht⟩ := all S s
  exact ⟨t,stoll_scheme_sum_lie L p fullLog A (H i) (H j) (H t) C (inc i) (inc j) (inc t) (ht.trans eq)⟩

end Q484.Curve


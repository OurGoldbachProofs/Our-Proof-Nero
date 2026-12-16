import Q484.Curve.StollHigh
import Q484.Curve.StollAugmented

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

set_option maxHeartbeats 4000000 in
theorem stoll_high_normalized
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform stollVeryAmple c)
    {K I B J : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsAlgClosed K] [Algebra k K] [Fintype J]
    [AddCommGroup B] [Module ℚ B]
    (A Y : AbelianVariety k) (f : C ⟶ A.variety) (π : A.variety ⟶ Y.variety)
    [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (hy : 1 < topologicalKrullDim Y.variety.left)
    (gen : ∀ (Z : Over (Spec (.of k))) [GrpObj Z] [IsCommMonObj Z]
      (i : Z ⟶ A.variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ x y, ∃ z : fieldSource k ⟶ Z, z ≫ i =
        (stollCurvePoints C A f x - stollCurvePoints C A f y).toMul) → Surjective i.left)
    (main : allPlacesAbelianLogarithm)
    {n : ℕ} (U : A.parameters (Fin n)) (hu : A.goodParameters U)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (Γ : AddSubgroup A.points) (L : A.points →+ (Fin n → K)) (hL : A.normalizedLog p U L)
    (H : AbelianVariety k) (inc : H.variety ⟶ A.variety) [IsMonHom inc]
    (pb : IsPullback inc.left H.variety.hom π.left Y.origin.left)
    (d r : I → ℕ)
    (split : lieSpace A.variety A.origin ≃ₗ[k] (∀ i, Fin (d i) → k))
    (b : lieSpace H.variety H.origin ≃ₗ[k] (∀ i : {i // d i ≤ r i}, Fin (d i.val) → k))
    (high : ∀ x (i : {i // d i ≤ r i}), split (factorDifferential A H inc x) i.val = b x i)
    (low : ∀ x i, r i < d i → split (factorDifferential A H inc x) i = 0)
    [Algebra.IsAlgebraic ℚ k]
    (W : ∀ i, Submodule K (Fin (d i) → K))
    (compare : ∀ v, algebraMap k K ∘ lieParameterEquiv A U hu v ∈ Submodule.span K (L '' (Γ : Set A.points)) ↔ ∀ i, algebraMap k K ∘ split v i ∈ W i)
    (stable : ∀ i (σ : k ≃ₐ[ℚ] k) (v : Fin (d i) → k),
      algebraMap k K ∘ v ∈ W i → algebraMap k K ∘ (σ ∘ v) ∈ W i)
    (rank : ∀ i, finrank K (W i) = min (r i) (d i))
    (project : ∀ i (v : Fin (d i) → k), v ≠ 0 →
      (∃ q : Fin (d i) → ℚ, v = algebraMap ℚ k ∘ q) →
      finrank K ((W i).map (Submodule.span K {algebraMap k K ∘ v}).mkQ) =
        min (r i) (d i - 1))
    (P : B)
    (D : Submodule ℚ (B →ₗ[ℚ] (TensorProduct ℤ ℚ Y.points))) [FiniteDimensional ℚ D]
    (G : (TensorProduct ℤ ℚ Y.points) → Submodule ℚ (B × (TensorProduct ℤ ℚ Y.points)))
    (Z : (TensorProduct ℤ ℚ Y.points) → Submodule k (lieSpace Y.variety Y.origin))
    (data : ∀ (m : ℕ) (g : Fin m → A.points) (F : FamilyGeometry A g),
      Set.range g ⊆ Γ → LinearIndependent K (L ∘ g) →
      Submodule.span K (L '' Set.range g) = Submodule.span K (L '' (Γ : Set A.points)) →
      ∀ a ∈ logPreimage Γ L K,
      ∀ H' : FamilyGeometry A (fun j : Option (Fin m) => j.elim a g),
      let b₀ := ((rationalTensor Y.points).comp (mapPoints A Y π)) a
      (∃ c : ℚ, c ≠ 0 ∧ (c • P,c • b₀) ∈ G b₀) ∧
      (∀ z ∈ Z b₀, ∃ w, ((0 : Fin F.d → k),w) ∈ stollAugmentedSpace U F a H' ∧ factorDifferential Y A π ((lieParameterEquiv A U hu).symm w) = z) ∧
      (finrank k (Z b₀) = 0 → ∀ w : (TensorProduct ℤ ℚ Y.points), ((0 : B),w) ∈ G b₀ →
        ∃ n : ℕ, 0 < n ∧ n • w = 0) ∧
      (∀ b : B, ∃ w, (b,w) ∈ G b₀) ∧
      (∀ f : B →ₗ[ℚ] (TensorProduct ℤ ℚ Y.points), (∀ b w, (b,w) ∈ G b₀ ↔ f b = w) → f ∈ D))
    [Algebra k C.left.functionField]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : Pts, Algebra k (stollStalk C x)]
    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    (uniformizer : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (uniformizer x))
    (res : ∀ x : Pts, stollStalk C x →ₐ[k] k) (param : ∀ x, res x (uniformizer x) = 0)
    (principal : C.left.functionFieldˣ → Pts →₀ ℤ)
    (productFormula : ∀ r, stollDegree (principal r) = 0)
    (mul : ∀ a b, principal (a * b) = principal a + principal b)
    (normalized : ∀ x (u : (stollStalk C x)ˣ) (n : ℕ) (r : C.left.functionFieldˣ),
      r.val = algebraMap (stollStalk C x) C.left.functionField (u.val * uniformizer x ^ n) → principal r x = n)
    (v : Y.points → J → k) (embedding : stollProjectiveEmbedding Y v) (w : J → C.left.functionField)
    (chart : ∀ x i, v (mapPoints A Y π (stollCurvePoints C A f x)) i ≠ 0 → w i ≠ 0 ∧ ∀ j, ∃ u : stollStalk C x,
      algebraMap (stollStalk C x) C.left.functionField u = w j / w i ∧ res x u = v (mapPoints A Y π (stollCurvePoints C A f x)) j / v (mapPoints A Y π (stollCurvePoints C A f x)) i) :
    (∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
      [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
      Dense {z : T | IsAlgebraic ℚ_[q] z} →
      ∀ N : A.points →+ (Fin n → T), A.normalizedLog q U N →
        commonZeros Γ (stollCurvePoints C A f) L K = commonZeros Γ (stollCurvePoints C A f) N T) ∧
    ∃ R : Pts →₀ ℤ, (∀ x, ∃ i, v (mapPoints A Y π (stollCurvePoints C A f x)) i ≠ 0 ∧
      ∃ h : w i ≠ 0, R x = principal (Units.mk0 (w i) h)⁻¹ x) ∧
    stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f)) ≤ (stollDegree R).toNat ∧
    (commonZeros Γ (stollCurvePoints C A f) L K).Finite ∧
    ((commonZeros Γ (stollCurvePoints C A f) L K).ncard : ℝ) ≤
      (stollDegree R).toNat *
      (max 1 (c (finrank k (lieSpace Y.variety Y.origin))
        (stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f))))) ^ (1 + finrank ℚ D) := by
  classical
  obtain ⟨m,g,F,x,hg,hi,hx,eq,spans,all⟩ := stoll_normalized_family main U hu Γ p hd L hL
  refine ⟨fun q _ T _ _ _ _ _ _ hT N hn => (all q T hT N hn).2.1 _ (stollCurvePoints C A f),?_⟩
  have hs : Submodule.span K (L '' Set.range g) = Submodule.span K (L '' (Γ : Set A.points)) := by
    rw [← spans, ← Set.range_comp]
    unfold columnsAt
    exact congrArg (fun f => Submodule.span K (Set.range f)) (funext fun j => funext fun i => (eq i j).symm)
  let q := (rationalTensor Y.points).comp (mapPoints A Y π)
  have pre (y : TensorProduct ℤ ℚ Y.points) (hy : y ∈ q '' logPreimage Γ L K) :
      ∃ a ∈ logPreimage Γ L K, q a = y := hy
  choose! a ha he using pre
  let aug := fun y => Classical.choice (family_geometry A (fun j : Option (Fin m) => j.elim (a y) g))
  let T := fun y => stollAugmentedSpace U F (a y) (aug y)
  refine stoll_high_quotient C ggk A Y f π hxC hy gen (stollMatrix U F) hx Γ L spans H inc pb
    (lieParameterEquiv A U hu) d r split b high low W compare stable rank project P D G T Z ?_
    uniformizer irr res param principal productFormula mul normalized v embedding w chart
  intro y hy'
  obtain ⟨onto,params⟩ := stoll_augmented_data main U hu F Γ p hd L hL x hx eq spans (a y) (ha y hy') (aug y)
  refine ⟨onto,params,?_⟩
  have h := data m g F hg hi hs (a y) (ha y hy') (aug y)
  dsimp only at h
  have e := he y hy'
  unfold q at e
  rw [e] at h
  exact h

end Q484.Curve

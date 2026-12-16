import Q484.Curve.QuotientProjected
import Q484.Curve.Fixed

namespace Q484.Curve
open Module

theorem maximal_log_tuple {A V K : Type*} [AddCommGroup A] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Γ : AddSubgroup A) (L : A →+ V) :
    ∃ (r : ℕ) (g : Fin r → A), Set.range g ⊆ Γ ∧ LinearIndependent K (L ∘ g) ∧
      Submodule.span K (L '' Set.range g) = Submodule.span K (L '' (Γ : Set A)) := by
  classical
  obtain ⟨S,hs,hg,hb⟩ := fixed_columns Γ L K
  let := hs.fintype
  let v := fun j : S => L j.val
  obtain ⟨J,a,ha,he,hi⟩ := exists_linearIndependent' K v
  let := Fintype.ofInjective a ha
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,fun j => (a (e j)).val,?_,hi.comp e e.injective,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact hg (a (e j)).property
  rw [← Set.range_comp, ← hb]
  change Submodule.span K (Set.range ((v ∘ a) ∘ e)) = _
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, he]
  have eq : Set.range v = L '' S := by
    ext y
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j.val,j.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [eq]

theorem log_span_of_tuple {A V K : Type*} [AddCommGroup A] [Field K]
    [AddCommGroup V] [Module K V] {J : Type*} (Γ : AddSubgroup A) (L : A →+ V)
    (g : J → A) (hg : Set.range g ⊆ Γ)
    (hs : Submodule.span K (L '' Set.range g) = Submodule.span K (L '' (Γ : Set A))) :
    Submodule.span K (L '' (AddSubgroup.closure (Set.range g) : Set A)) =
      Submodule.span K (L '' (Γ : Set A)) := by
  have hle : AddSubgroup.closure (Set.range g) ≤ Γ := by
    rw [AddSubgroup.closure_le]
    exact hg
  refine le_antisymm (Submodule.span_mono (Set.image_mono hle)) ?_
  rw [← hs]
  exact Submodule.span_mono (Set.image_mono AddSubgroup.subset_closure)

end Q484.Curve
namespace Q484.Curve
open Q484.Local Q484.Spread CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank MvPolynomial Module
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K]

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra K L]
    {a d b : ℕ} {J : Type} [Fintype J]

set_option maxHeartbeats 1000000 in
theorem quotient_projected_arbitrary (H A B Q : AbelianVariety K)
    (q : A.variety ⟶ Q.variety) [IsMonHom q] [LocallyOfFiniteType q.left] [Surjective q.left]
    (i : H.variety ⟶ A.variety) [IsMonHom i] [Mono i.left]
    (pb : IsPullback i.left H.variety.hom q.left Q.origin.left)
    (f : B.variety ⟶ Q.variety) [IsMonHom f]
    (C : A.parameters (Fin a)) (hc : A.goodParameters C)
    (D : B.parameters (Fin d)) (hd : B.goodParameters D)
    (E : Q.parameters (Fin b)) (he : Q.goodParameters E)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (logA : A.points →+ (Fin a → L)) (ha : A.normalizedLog p C logA)
    (logB : B.points →+ (Fin d → L)) (hb : B.normalizedLog p D logB)
    (logQ : Q.points →+ (Fin b → L)) (hq : Q.normalizedLog p E logQ)
    (Γ : AddSubgroup A.points) (P : B.points) (hx : AlgebraicIndependent K (logB P))
    (π : J → (B.variety ⟶ Q.variety)) [∀ j, IsMonHom (π j)]
    (g : J → A.points) (hg : Set.range g ⊆ Γ)
    (spans : Submodule.span L (logA '' Set.range g) = Submodule.span L (logA '' (Γ : Set A.points)))
    (n : ℕ) (hn : 0 < n) (proj : ∀ j, mapPoints B Q (π j) P = n • mapPoints A Q q (g j))
    (sub : ∀ w : lieSpace H.variety H.origin,
      algebraMap K L ∘ chartDerivative (C.pull i (MonObj.one_comp (X := fieldSource K) i)) w ∈
        Submodule.span L (logA '' (Γ : Set A.points))) :
    let M := Matrix.of fun (k : Fin b) (j : J) => MvPolynomial.C (n : K)⁻¹ *
      ∑ l : Fin d, MvPolynomial.C ((B.trivialExtension.coordinateMatrix D
        (B.trivial_goodParameters D hd) (E.pull (π j) (MonObj.one_comp (X := fieldSource K) (π j)))) k l) * MvPolynomial.X l
    let df := B.trivialExtension.coordinateMatrix D (B.trivial_goodParameters D hd)
      (E.pull f (MonObj.one_comp (X := fieldSource K) f))
    (rationalTensor Q.points (mapPoints B Q f P) ∈ Submodule.span ℚ
      (rationalTensor Q.points '' (mapPoints A Q q '' logPreimage Γ logA L)) ↔
      ∀ y : Fin d → K, finrank K (columnsAt M y) = finrank L (columnsAt M (logB P)) →
        Matrix.toLin' df y ∈ columnsAt M y) := by
  intro M df
  have heq := log_span_of_tuple Γ logA g hg spans
  have pre : logPreimage Γ logA L = logPreimage (AddSubgroup.closure (Set.range g)) logA L := by
    unfold logPreimage
    rw [heq]
  rw [pre]
  refine quotient_projected_test H A B Q q i pb f C hc D hd E he p logA ha logB hb
    logQ hq _ P hx π g rfl n hn proj ?_
  rw [heq]
  exact sub

end
end Q484.Curve


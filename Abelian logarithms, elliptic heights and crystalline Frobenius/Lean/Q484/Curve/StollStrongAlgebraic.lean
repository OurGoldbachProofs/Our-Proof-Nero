import Q484.Curve.StollRangeRank
import Q484.Curve.StollDescendedClosure
import Q484.Curve.StollAllPlacesCount
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false

variable {k F K : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]
    [IsAlgClosure k F] [IsAlgClosed F] [Algebra.IsAlgebraic k F] [Algebra.IsAlgebraic ℚ F]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra F K] [IsAlgClosed K]
    {n : ℕ}

variable (B : AbelianVariety k) (X : Over (Spec (.of k))) (g : X ⟶ B.variety)
local notation "AV" => modelBaseObject B F
local notation "ee" => modelBaseIso B F
local notation "cc" => ambientBase X F
local notation "ff" => stollCurvePoints (ambientBase X F) (modelBaseObject B F)
    (CategoryTheory.Functor.map (Over.pullback (fieldSpecMap k F)) g)

theorem stoll_strong_algebraic (main : allPlacesAbelianLogarithm)
    (U : B.variety.left.Opens)
    (h : pointSupport (AV).variety (AV).origin ∈ (pullback.fst B.variety.hom (fieldSpecMap k F)) ⁻¹ᵁ U)
    (s : Fin n → Γ(B.variety.left,U))
    (good : (AV).goodParameters (stollBaseChart B U h s))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})

    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform stollVeryAmple c)
    [IsProper (cc).hom] [IsIntegral (cc).left]
    (hxC : topologicalKrullDim (cc).left ≤ 1)
    (gen : ∀ (Z : Over (Spec (.of F))) [GrpObj Z] [IsCommMonObj Z]
      (i : Z ⟶ (AV).variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ x y, ∃ z : fieldSource F ⟶ Z, z ≫ i = (ff x - ff y).toMul) → Surjective i.left)
    [Algebra F (cc).left.functionField]
    [∀ x : fieldSource F ⟶ cc, IsDiscreteValuationRing (stollStalk cc x)]
    [∀ x : fieldSource F ⟶ cc, IsScalarTower F (stollStalk cc x) (cc).left.functionField]
    (uniformizer : ∀ x : fieldSource F ⟶ cc, stollStalk cc x) (irr : ∀ x, Irreducible (uniformizer x))
    (emptySection : ∃ D, stollSections cc uniformizer irr D = ⊥)
    (existsSection : ∃ bound : ℤ, ∀ D, bound ≤ stollDegree D → stollSections cc uniformizer irr D ≠ ⊥)
    (polar : ∀ (H : AbelianVariety F) (i : H.variety ⟶ (AV).variety) [IsMonHom i] [IsClosedImmersion i.left],
      ∃ (D : AbelianVariety F) (φ : (AV).variety ⟶ D.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ B.points)]
    (rank : finrank ℚ (TensorProduct ℤ ℚ B.points) + 2 ≤ n)
    (projective : ∀ Y : AbelianVariety F, ∃ (J : Type) (_ : Fintype J) (v : Y.points → J → F),
      stollProjectiveEmbedding Y v)
    (homFinite : ∀ R Y : AbelianVariety F, FiniteDimensional ℚ (stollHomSpace R Y))
    (split : ∀ (R D : AbelianVariety F) (u : R.variety ⟶ D.variety) [IsMonHom u],
      Function.Surjective (mapPoints R D u) →
      ∃ (a : D.variety ⟶ R.variety) (_ : IsMonHom a) (t : ℕ), 0 < t ∧ a ≫ u = D.multiplication (t : ℤ)) :
    ∃ (Z : Over (Spec (.of k))) (i : Z ⟶ B.variety),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      AlgebraicGeometry.IsFinite Z.hom ∧
      ∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra F T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] (j : (AV).points →+ G)
          (log : G →+ (Fin n → T)), Continuous log → (AV).normalizedLog q (stollBaseChart B U h s) (log.comp j) →
          ∀ a ∈ Set.range ff, j a ∈ closure (j '' ((modelInclusion AV B ee).range : Set (AV).points)) →
          ∃ y : Over.mk (fieldSpecMap k F) ⟶ Z, y ≫ i = (modelPointEquiv AV B ee a).toMul := by
  obtain ⟨L,hn,_⟩ := main F p K hd AV n (stollBaseChart B U h s) good
  apply stoll_descended_closure B X g main U h s good p hd L hn
  obtain ⟨fd,le⟩ := stoll_range_rank (modelInclusion AV B ee)
  letI := fd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fin,_⟩ :=
    stoll_all_places_count cc main ggk p AV (CategoryTheory.Functor.map (Over.pullback (fieldSpecMap k F)) g)
      hxC gen hd (modelInclusion AV B ee).range L (stollBaseChart B U h s) good hn uniformizer irr
      emptySection existsSection polar ((Nat.add_le_add_right le 2).trans rank) projective homFinite split
  exact fin

end Q484.Curve

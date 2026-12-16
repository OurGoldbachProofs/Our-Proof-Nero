import Q484.Curve.DiagonalDualTangent
import Q484.Curve.CurveAnalyticMap
import Q484.Curve.CurveSeparating
import Q484.Curve.CurvePairData
import Q484.Curve.DiagonalIndependent
import Q484.Curve.DiagonalAbelianOrder
import Q484.Curve.DiagonalFactor
import Q484.Curve.SplitAbelianOrder
import Q484.Curve.DiagonalForms
import Q484.Curve.IsogenyAbelianOrder
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj
attribute [local instance] Q484.Geometry.VectorExtension.ambientTopology
open CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra fieldPointModule endTensorModule
variable {F K L : Type}  [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] 
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 4000000 in
theorem curve_map_order [CharZero F] [Algebra ℚ L] [IsAlgClosed F] [CharZero K]
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    [IsDomain Γ(X.left, U)] [Algebra Γ(X.left, U) K] [IsFractionRing Γ(X.left, U) K]
    [IsScalarTower F Γ(X.left, U) K]
    (x : L → (Over.mk (fieldSpecMap F L) ⟶ X))
    (hx : ∀ z, (x z).left (⊥ : PrimeSpectrum L) ∈ U)
    (s : Γ(X.left, U)) (hs0 : Transcendental F (sectionValue U s (x 0).left (hx 0)))
    (S : Finset Γ(X.left, U)) (hs : Algebra.adjoin F (S : Set Γ(X.left, U)) = ⊤)
    (hS : ∀ a ∈ S, AnalyticAt L (fun z => sectionValue U a (x z).left (hx z)) 0)
    (t : Γ(X.left, U))
    (ht : (fun z => sectionValue U t (x z).left (hx z)) =ᶠ[𝓝 0]
      fun z => sectionValue U t (x 0).left (hx 0) + z)

    {I : Type} [Fintype I] (m n d e : I → ℕ) (σ : I → Type*) [∀ i, Fintype (σ i)]
    {D M : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [∀ i, Module (D i) (M i)]
    [∀ i, IsScalarTower ℚ (D i) (M i)]
    (P : ∀ i, Basis (Fin (m i)) (D i) (M i))
    (split : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (σ i → Matrix (Fin (n i)) (Fin (n i)) F))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L] [∀ j, CharZero (D j)]
    (A : I → AbelianVariety F)
    {k : Type} [Field k] [CharZero k] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F]
    (Bfac : I → AbelianVariety k) (iso : ∀ j, (A j).variety ≅ ambientBase (Bfac j).variety F)
    [∀ j, IsMonHom (iso j).hom]
    [∀ j, IsMonHom (iso j).inv]
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (Cfac : ∀ j, (A j).parameters (Fin (d j))) (hgfac : ∀ j, (A j).goodParameters (Cfac j))

    (B₀ : AbelianVariety k) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom]
    (rat : ∀ j, (ℚ ⊗[ℤ] (Bfac j).points) ≃ₗ[ℚ] M j)

    (R : ∀ j, (ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) ≃ₐ[ℚ] D j)
    (transport : ∀ j (s : ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) (v : ℚ ⊗[ℤ] (Bfac j).points),
      rat j (s • v) = R j s • rat j v)
    (πk : ∀ i, Fin (e i) → (B₀.variety ⟶ (Bfac i).variety)) [∀ i b, IsMonHom (πk i b)]
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E)
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (A i).variety)) [∀ i b, IsMonHom (π i b)]
    (ProdA : AbelianVariety F) (proj : ∀ j : Σ i, Fin (e i), ProdA.variety ⟶ (A j.1).variety)
    [∀ j, IsMonHom (proj j)]
    (hprod : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (A j.1).variety) ProdA.variety proj))
    (φ : A₀.variety ⟶ ProdA.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (fac : ∀ i b, φ ≫ proj ⟨i,b⟩ = π i b)
    (sq : ∀ i b, π i b ≫ (iso i).hom =
      iso₀.hom ≫ (Over.pullback (fieldSpecMap k F)).map (πk i b))
    (hU : IsAffineOpen U) (morph : X ⟶ A₀.variety)
    (y : L → A₀.trivialExtension.ambientPoints L) (ey : ∀ z, (y z).toMul = x z ≫ morph)
    (c : E) (hzero : c ∈ Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))))
    (proper : Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))) ≠ ⊤)
    (hk : Algebra.trdeg F K ≤ 1)
    (hopen : ∀ (Z : Scheme.{0}) (π₁ π₂ : Z ⟶ X.left) (diff : Z ⟶ A₀.variety.left)
        (Δ : X.left ⟶ Z), IsPullback π₁ π₂ X.hom X.hom →
        Δ ≫ π₁ = 𝟙 _ → Δ ≫ π₂ = 𝟙 _ →
        (∀ (T : Over (Spec (.of F))) (u v : T ⟶ X) (q : T.left ⟶ Z),
          q ≫ π₁ = u.left → q ≫ π₂ = v.left →
          q ≫ diff = ((u ≫ morph) * (v ≫ morph)⁻¹).left) →
        ∃ (W : Z.Opens) (hp : W ≤ π₁ ⁻¹ᵁ U) (hq : W ≤ π₂ ⁻¹ᵁ U)
          (hD : W ≤ diff ⁻¹ᵁ C₀.U) (hΔ : U ≤ Δ ⁻¹ᵁ W),
          RingHom.ker (Δ.appLE W U hΔ).hom ≤
            Ideal.span {π₁.appLE U W hp t - π₂.appLE U W hq t} ∧
          ∃ ev : Fin g → Γ(X.left, U) →ₐ[F] F,
          ∀ w : Fin g → F, ∃ v : Fin g → Γ(Z,W) →+* DualNumber F,
            (∀ i a, (v i a).fst = ev i (Δ.appLE W U hΔ a)) ∧
            (∀ j, ∑ i, (v i (diff.appLE C₀.U W hD (C₀.coord j))).snd = w j)) :
    ∃ f : L → E, AnalyticAt L f 0 ∧ f 0 = c ∧
      ambientLogPrimitive A₀.trivialExtension C₀ y trans.toLinearMap c f ∧
      (ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 1 ∨
        ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 2) := by
  classical
  obtain ⟨Z,π₁,π₂,diff,Δ,pairMap,hp,h₁,h₂,hdiff,hdiag,d₁,d₂,hd,hglobal⟩ :=
    curvePairGlobal X U hU x hx A₀ morph
  let pair := diagonalPair (fun z => ambientEval U (x z) (hx z)) pairMap
  have hyDiff (w z : L) : pair w z ≫ diff = (y w - y z).toMul.left := by
    change _ = ((y w).toMul * (y z).toMul⁻¹).left
    rw [ey,ey]
    exact hdiff w z
  obtain ⟨hc,hy⟩ := curveAnalyticMap X U x hx S hs hS A₀ C₀ y Z diff pairMap pair rfl hyDiff
  obtain ⟨_,δ,hu⟩ := curve_separating (K := K) X U x hx S hs t ht
  obtain ⟨W,hp,hq,hD,hΔ,ker,full⟩ := hopen Z π₁ π₂ diff Δ hp d₁ d₂ hglobal
  obtain ⟨r,hr⟩ := diagonal_factor X U t A₀.trivialExtension C₀
    (A₀.trivial_goodParameters C₀ good₀) Z W π₁ π₂ diff Δ hp hq hD hΔ hd ker
  obtain ⟨ev,hev⟩ := full
  have hres : (Δ.appLE W U hΔ).hom (π₁.appLE U W hp t - π₂.appLE U W hq t) = 0 := by
    rw [map_sub]
    apply sub_eq_zero.mpr
    have he : π₁.appLE U W hp ≫ Δ.appLE W U hΔ = π₂.appLE U W hq ≫ Δ.appLE W U hΔ := by
      rw [Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE]
      have transport (a b : X.left ⟶ X.left) (e : a = b) (ha : U ≤ a ⁻¹ᵁ U) (hb : U ≤ b ⁻¹ᵁ U) :
          a.appLE U U ha = b.appLE U U hb := by subst b; rfl
      exact transport _ _ (d₁.trans d₂.symm) _ _
    exact ConcreteCategory.congr_hom he t
  have hz := diagonalDualTangent (K := K) (Δ.appLE W U hΔ).hom _ hres
    (fun i => diff.appLE C₀.U W hD (C₀.coord i)) r hr ev hev
  obtain ⟨a,T,hT,hord⟩ := diagonal_abelian_order X U x hx s hs0 S hs hS t ht m n d e σ P split
    A₀ C₀ p good₀ A Bfac iso orth ff polar main hdense Cfac hgfac
    B₀ iso₀ rat R transport πk log₀ norm₀ trans π ProdA proj hprod φ fac sq
    y hc hy c hzero proper hk δ (algebraMap Γ(X.left,U) K t) hu Z W π₁ π₂ diff Δ hp hq hD hΔ
    r hr pairMap pair rfl h₁ h₂ hyDiff hdiag hz
  have hre (j : Σ i, σ i) : Fintype.card (Fin (min (m j.1*n j.1) (a j)) ⊕
      Fin (a j - min (m j.1*n j.1) (a j))) = Fintype.card (Fin (a j)) := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨_,_,f,hf,hf0,⟨hprim,_⟩,horder,_⟩ := hord (fun j => Fintype.equivOfCardEq (hre j))
  exact ⟨f,hf,hf0,hprim,horder⟩

end Q484.Curve

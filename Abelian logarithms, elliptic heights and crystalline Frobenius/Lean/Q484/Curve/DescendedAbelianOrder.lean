import Q484.Curve.FieldEndOrder
import Q484.Curve.MixedInverse
import Q484.Curve.ModelInclusion
namespace Q484.Curve
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] Q484.Geometry.VectorExtension.ambientTopology
open CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra fieldPointModule endTensorModule
variable {F K L : Type}  [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] 
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 4000000 in
theorem descended_abelian_order [Algebra ℚ L] [IsAlgClosed F] [CharZero K]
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
    (split : ∀ i, (L ⊗[ℚ] D i) ≃ₐ[L] (σ i → Matrix (Fin (n i)) (Fin (n i)) L))
    (a : (Σ i, σ i) → ℕ)
    (localLog : ∀ i, M i →+ (Fin (d i) → L))
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (Jtan : E ≃ₗ[L] (∀ i, Fin (e i) → Fin (d i) → L))
    (equiv : ∀ j r x, stackedFactorLog n d σ a T localLog j (r • x) =
      split j.1 ((1 : L) ⊗ₜ[ℚ] r) j.2 * stackedFactorLog n d σ a T localLog j x)
    (re : ∀ j : Σ i, σ i, (Fin (min (m j.1*n j.1) (a j)) ⊕
      Fin (a j - min (m j.1*n j.1) (a j))) ≃ Fin (a j))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L] [∀ j, CharZero (D j)]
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
    (logfac : ∀ j, (A j).points →+ (Fin (d j) → L)) (hl : ∀ j, (A j).normalizedLog p (Cfac j) (logfac j))
    (B₀ : AbelianVariety k) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom]
    (rat : ∀ j, (ℚ ⊗[ℤ] (Bfac j).points) ≃ₗ[ℚ] M j)

    (R : ∀ j, (ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) ≃ₐ[ℚ] D j)
    (transport : ∀ j (s : ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) (v : ℚ ⊗[ℤ] (Bfac j).points),
      rat j (s • v) = R j s • rat j v)
    (compat : ∀ j b, logfac j (modelInclusion (A j) (Bfac j) (iso j) b) = localLog j (rat j (rationalTensor ((Bfac j).points) b)))
    (πk : ∀ i, Fin (e i) → (B₀.variety ⟶ (Bfac i).variety)) [∀ i b, IsMonHom (πk i b)]
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E)
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (A i).variety)) [∀ i b, IsMonHom (π i b)]
    (ProdA : AbelianVariety F) (proj : ∀ j : Σ i, Fin (e i), ProdA.variety ⟶ (A j.1).variety)
    [∀ j, IsMonHom (proj j)]
    (hprod : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (A j.1).variety) ProdA.variety proj))
    (φ : A₀.variety ⟶ ProdA.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left]
    (fac : ∀ i b, φ ≫ proj ⟨i,b⟩ = π i b)
    (sq : ∀ i b, π i b ≫ (iso i).hom =
      iso₀.hom ≫ (Over.pullback (fieldSpecMap k F)).map (πk i b))
    (htrans : ∀ v i b k, Jtan (trans v) i b k =
      ∑ l, algebraMap F L ((A₀.trivialExtension.coordinateMatrix C₀
        (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i b)
          (MonObj.one_comp (X := fieldSource F) (π i b)))) k l) * v l)
    (y : L → A₀.trivialExtension.ambientPoints L)
    (hc : Tendsto (fun z => y z - y 0) (𝓝 0) (@nhds _ (A₀.trivialExtension.ambientTopology (L := L)) 0))
    (hy : AnalyticAt L (fun z => A₀.trivialExtension.ambientCoord C₀ (y z - y 0)) 0)
    (c : E) (hzero : c ∈ Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))))
    (proper : Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))) ≠ ⊤)
    (hk : Algebra.trdeg F K ≤ 1)
    (Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F))
    (δ : Derivation F K K) (u : K) (hu : δ u = 1)
    (pull : Module.Dual F (Fin g → F) →ₗ[F] Module.Dual K (Derivation F K K))
    (hpull : Function.Injective pull)
    (hchart : ∀ k i c l, Jbase (Pi.single k 1) i c l =
      (A₀.trivialExtension.coordinateMatrix C₀
        (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i c)
          (MonObj.one_comp (X := fieldSource F) (π i c)))) l k)
    (Z : Scheme.{0}) (W : Z.Opens) (π₁ π₂ : Z ⟶ X.left) (diff : Z ⟶ A₀.trivialExtension.total.left)
    (Δ : X.left ⟶ Z) (hp : W ≤ π₁ ⁻¹ᵁ U) (hq : W ≤ π₂ ⁻¹ᵁ U)
    (hD : W ≤ diff ⁻¹ᵁ C₀.U) (hΔ : U ≤ Δ ⁻¹ᵁ W)
    (r : Fin g → Γ(Z, W))
    (hfactor : ∀ i, diff.appLE C₀.U W hD (C₀.coord i) =
      (π₁.appLE U W hp t - π₂.appLE U W hq t) * r i)
    (pairMap : Spec (.of (Γ(X.left, U) ⊗[F] Γ(X.left, U))) ⟶ Z)
    (pair : L → L → (Spec (.of L) ⟶ Z))
    (hpair : pair = diagonalPair (fun z => ambientEval U (x z) (hx z)) pairMap)
    (h₁ : ∀ w z, pair w z ≫ π₁ = (x w).left)
    (h₂ : ∀ w z, pair w z ≫ π₂ = (x z).left)
    (hdiff : ∀ w z, pair w z ≫ diff = (y w - y z).toMul.left)
    (hdiag : ∀ z, pair z z = (x z).left ≫ Δ)
    (hdiagonal : ∀ k, pull (LinearMap.proj k) δ =
      algebraMap Γ(X.left, U) K (Δ.appLE W U hΔ (r k))) :
    ∃ f : L → E, AnalyticAt L f 0 ∧ f 0 = c ∧
      (ambientLogPrimitive A₀.trivialExtension C₀ y trans.toLinearMap c f ∧
      (∀ᶠ z in 𝓝 0, ∀ w, restrictPoints A₀.trivialExtension.total (fieldPointArrow F L) w = y z - y 0 →
        f z = c + trans (log₀ w))) ∧
    (ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 1 ∨
      ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 2) ∧
      (2 ≤ ∑ j, finrank K (curveStack (re j) (fun b p => pull ((LinearMap.proj p).comp (stackedProjection n d e σ a T Jbase j b)) δ)) *
        (a j - min (m j.1 * n j.1) (a j)) → ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x)))) (localIntegralTaylor f) 1) := by
  let incl := fun j => modelInclusion (A j) (Bfac j) (iso j)
  let ι₀ := modelInclusion A₀ B₀ iso₀
  let forward := mixedArrow B₀ Bfac e πk
  obtain ⟨backward,N,hN,hf,hb⟩ := mixedArrow_inverse A₀ A e B₀ Bfac iso₀ iso π πk sq ProdA proj hprod φ fac
  have hπ : ∀ x i b, mapPoints A₀ (A i) (π i b) (ι₀ x) = incl i (forward x i b) := by
    intro x i b

    apply Additive.toMul.injective
    exact modelInclusion_natural A₀ B₀ iso₀ (A i) (Bfac i) (iso i) (π i b) (πk i b) (sq i b) x
  refine field_end_order X U x hx s hs0 S hs hS t ht m n d e σ P split a localLog T Jtan
    equiv re A₀.trivialExtension C₀ p (A₀.trivial_goodParameters C₀ good₀) A Bfac iso orth
    ff polar main hdense Cfac hgfac logfac hl incl (fun j => modelInclusion_apply (A j) (Bfac j) (iso j)) rat (fun j => modelInclusion_injective (A j) (Bfac j) (iso j)) R transport compat
    forward backward N hN hf hb A₀ C₀ good₀ log₀ norm₀ ι₀ trans π hπ htrans log₀ norm₀ y hc hy
    trans.toLinearMap.toContinuousLinearMap c hzero proper hk Jbase δ u hu pull hpull
    (LinearEquiv.refl F _) ?_ Z W π₁ π₂ diff Δ hp hq hD hΔ r hfactor pairMap pair hpair
    h₁ h₂ hdiff hdiag hdiagonal
  intro k i b l
  change Jtan (trans (Pi.single k 1)) i b l = algebraMap F L (Jbase (Pi.single k 1) i b l)
  rw [htrans,hchart]
  simp [Pi.single_apply]

end Q484.Curve






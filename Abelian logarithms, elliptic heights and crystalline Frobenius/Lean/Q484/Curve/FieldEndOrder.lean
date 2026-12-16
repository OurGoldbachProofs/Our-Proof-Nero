import Q484.Curve.DescendedSchemeOrder
import Q484.Curve.FieldEndAction
import Q484.Geometry.Milne
namespace Q484.Curve
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] Q484.Geometry.VectorExtension.ambientTopology
open Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra
variable {F K L : Type}  [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] 
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

theorem fieldEndDivisible {k : Type} [Field k] [Algebra k F] [IsAlgClosed F]
    (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom]
    (ff : A.MilneFiniteFlat) :
    ∀ n : ℕ, 0 < n → Function.Surjective (fun x : B.pointsOver F => n • x) := by
  intro n hn x
  obtain ⟨hf,hflat⟩ := ff n hn
  have := A.finite_flat_onto (A.multiplication n).left
  let e := modelPointEquiv A B iso
  obtain ⟨y,hy⟩ := A.multiplication_surjective n (e.symm x)
  refine ⟨e y, ?_⟩
  exact (map_nsmul e n y).symm.trans ((congrArg e hy).trans (e.apply_symm_apply x))

attribute [local instance] fieldPointModule endTensorModule
set_option maxHeartbeats 5000000 in
theorem field_end_order [Algebra ℚ L] [IsAlgClosed F] [CharZero K]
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
    {G : Type*} [AddCommGroup G]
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
    {J : AbelianVariety F} (Y : VectorExtension J) {d₀ : ℕ} (C : Y.parameters (Fin d₀))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good : Y.goodParameters C)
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
    (incl : ∀ i, (Bfac i).points →+ (A i).points)
    (base : ∀ i x, (modelPointEquiv (A i) (Bfac i) (iso i) (incl i x)).toMul =
      (Over.homMk (fieldSpecMap k F) (by simp [fieldSource]) : Over.mk (fieldSpecMap k F) ⟶ fieldSource k) ≫ x.toMul)
    (rat : ∀ j, (ℚ ⊗[ℤ] (Bfac j).points) ≃ₗ[ℚ] M j)
    (inj : ∀ j, Function.Injective (incl j))
    (R : ∀ j, (ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) ≃ₐ[ℚ] D j)
    (transport : ∀ j (s : ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) (v : ℚ ⊗[ℤ] (Bfac j).points),
      rat j (s • v) = R j s • rat j v)
    (compat : ∀ j b, logfac j (incl j b) = localLog j (rat j (rationalTensor ((Bfac j).points) b)))
    (forward : G →+ (∀ i, Fin (e i) → (Bfac i).points))
    (backward : (∀ i, Fin (e i) → (Bfac i).points) →+ G)
    (N : ℕ) (hN : 0 < N)
    (hf : ∀ x, backward (forward x) = N • x)
    (hb : ∀ w, forward (backward w) = N • w)
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g)) (good₀ : A₀.goodParameters C₀)
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (ι₀ : G →+ A₀.points) (trans : (Fin g → L) ≃ₗ[L] E)
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (A i).variety)) [∀ i b, IsMonHom (π i b)]
    (hπ : ∀ x i b, mapPoints A₀ (A i) (π i b) (ι₀ x) = incl i (forward x i b))
    (htrans : ∀ v i b k, Jtan (trans v) i b k =
      ∑ l, algebraMap F L ((A₀.trivialExtension.coordinateMatrix C₀
        (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i b)
          (MonObj.one_comp (X := fieldSource F) (π i b)))) k l) * v l)
    (localIntegral : Y.points →+ (Fin d₀ → L)) (hnorm : Y.normalizedLog p C localIntegral)
    (y : L → Y.ambientPoints L)
    (hc : Tendsto (fun z => y z - y 0) (𝓝 0) (𝓝 0))
    (hy : AnalyticAt L (fun z => Y.ambientCoord C (y z - y 0)) 0)
    (changeBasis : (Fin d₀ → L) →L[L] E) (c : E) (hzero : c ∈ Submodule.span L (Set.range fun x => trans (log₀ (ι₀ x))))
    (proper : Submodule.span L (Set.range fun x => trans (log₀ (ι₀ x))) ≠ ⊤)
    (hk : Algebra.trdeg F K ≤ 1)
    {V : Type*} [AddCommGroup V] [Module F V]
    (Jbase : V ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F))
    (δ : Derivation F K K) (u : K) (hu : δ u = 1)
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (hpull : Function.Injective pull)
    (B : (Fin d₀ → F) ≃ₗ[F] V)
    (hbase : ∀ k i c l, Jtan (changeBasis (Pi.single k 1)) i c l =
      algebraMap F L (Jbase (B (Pi.single k 1)) i c l))
    (Z : Scheme.{0}) (W : Z.Opens) (π₁ π₂ : Z ⟶ X.left) (diff : Z ⟶ Y.total.left)
    (Δ : X.left ⟶ Z) (hp : W ≤ π₁ ⁻¹ᵁ U) (hq : W ≤ π₂ ⁻¹ᵁ U)
    (hD : W ≤ diff ⁻¹ᵁ C.U) (hΔ : U ≤ Δ ⁻¹ᵁ W)
    (r : Fin d₀ → Γ(Z, W))
    (hfactor : ∀ i, diff.appLE C.U W hD (C.coord i) =
      (π₁.appLE U W hp t - π₂.appLE U W hq t) * r i)
    (pairMap : Spec (.of (Γ(X.left, U) ⊗[F] Γ(X.left, U))) ⟶ Z)
    (pair : L → L → (Spec (.of L) ⟶ Z))
    (hpair : pair = diagonalPair (fun z => ambientEval U (x z) (hx z)) pairMap)
    (h₁ : ∀ w z, pair w z ≫ π₁ = (x w).left)
    (h₂ : ∀ w z, pair w z ≫ π₂ = (x z).left)
    (hdiff : ∀ w z, pair w z ≫ diff = (y w - y z).toMul.left)
    (hdiag : ∀ z, pair z z = (x z).left ≫ Δ)
    (hdiagonal : ∀ k, pull ((LinearMap.proj k).comp B.symm.toLinearMap) δ =
      algebraMap Γ(X.left, U) K (Δ.appLE W U hΔ (r k))) :
    ∃ f : L → E, AnalyticAt L f 0 ∧ f 0 = c ∧
      (ambientLogPrimitive Y C y changeBasis.toLinearMap c f ∧
      (∀ᶠ z in 𝓝 0, ∀ w, restrictPoints Y.total (fieldPointArrow F L) w = y z - y 0 →
        f z = c + changeBasis (localIntegral w))) ∧
    (ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (ι₀ x)))) (localIntegralTaylor f) 1 ∨
      ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (ι₀ x)))) (localIntegralTaylor f) 2) ∧
      (2 ≤ ∑ j, finrank K (curveStack (re j) (fun b p => pull ((LinearMap.proj p).comp (stackedProjection n d e σ a T Jbase j b)) δ)) *
        (a j - min (m j.1 * n j.1) (a j)) → ExactIntegralOrder (Submodule.span L (Set.range fun x => trans (log₀ (ι₀ x)))) (localIntegralTaylor f) 1) := by
  let rho (j : I) (g : (Bfac j).variety ⟶ (Bfac j).variety) [IsMonHom g] : D j :=
    R j (rationalTensor (fieldEndRing (Bfac j) F) (fieldEnd (Bfac j) F g))
  have rhoact (j : I) (g : (Bfac j).variety ⟶ (Bfac j).variety) [IsMonHom g] (x : (Bfac j).points) :
      rat j (rationalTensor (Bfac j).points (geomPointHom (Bfac j) (Bfac j) g x)) =
        rho j g • rat j (rationalTensor (Bfac j).points x) := by
    rw [fieldEndActs (Bfac j) F g x, transport]
  have rhof (j : I) (u v : (Bfac j).variety ⟶ (Bfac j).variety) [IsMonHom u] [IsMonHom v]
      (h : rho j u = rho j v) : u = v :=
    fieldEndFaithful (Bfac j) F (fieldEndDivisible (A j) (Bfac j) (iso j) (ff (A j)))
      u v ((R j).injective h)
  exact descended_scheme_order X U x hx s hs0 S hs hS t ht m n d e σ P split a localLog T Jtan
    equiv re Y C p good A Bfac iso orth ff polar main hdense Cfac hgfac logfac hl incl base rat inj
    rho rhoact rhof compat forward backward N hN hf hb A₀ C₀ good₀ log₀ norm₀ ι₀ trans π hπ htrans
    localIntegral hnorm y hc hy changeBasis c hzero proper hk Jbase δ u hu pull hpull B hbase
    Z W π₁ π₂ diff Δ hp hq hD hΔ r hfactor pairMap pair hpair h₁ h₂ hdiff hdiag hdiagonal

end Q484.Curve




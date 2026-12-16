import Q484.Curve.StollFrameFinite
import Q484.Curve.StollAllPlacesOrders
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module MvPolynomial
open scoped Classical CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [IsAlgClosed K]
    {n : ℕ} (C : Over (Spec (.of k))) [IsIntegral C.left] [IsProper C.hom]
local notation "Pts" => (fieldSource k ⟶ C)

theorem stoll_frame_orders (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (f : C ⟶ A.variety) (hxC : topologicalKrullDim C.left ≤ 1)
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (small : finrank K (Submodule.span K (L '' (Γ : Set A.points))) < n)
    (V : Submodule k (Fin n → k))
    (mem : ∀ v, v ∈ V ↔ algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points)))
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (G : Submodule k (PowerSeries k)) [FiniteDimensional k G]
    (expand : ∀ x : Pts, stollStalk C x →ₐ[k] PowerSeries k) (param : ∀ x, expand x (π x) = PowerSeries.X)
    (germ : ∀ x : Pts, G →ₗ[k] stollStalk C x)
    (o : Pts) (frame : Pts → C.left.functionFieldˣ) (finite : (Set.range frame).Finite)
    (relation : ∀ x w, algebraMap (stollStalk C x) C.left.functionField (germ x w) =
      (frame x).val * algebraMap (stollStalk C o) C.left.functionField (germ o w))
    (jet : Pts → G →ₗ[k] PowerSeries k)
    (compat : ∀ x w, jet x w = expand x (germ x w))
    (atOrigin : ∀ w : G, jet o w = w.val)
    (sections : ∀ (D : Pts → ℕ) (s : Finset Pts), D o = 0 → (∀ x, x ∈ s ↔ D x ≠ 0) →
      ∃ F : Submodule k (PowerSeries k), FiniteDimensional k F ∧
        (∀ u ∈ canonicalMinus G jet D, ∀ f ∈ F, u*f ∈ G) ∧
        finrank k F + finrank k G =
          (∑ x ∈ s, D x) + 1 + finrank k (canonicalMinus G jet D))
    (pull : Module.Dual k ((Fin n → k) ⧸ V) →ₗ[k] G) (inj : Function.Injective pull)
    (ordinary : ∃ l, PowerSeries.coeff 0 (pull l).val ≠ 0)
    (c : Pts → ℕ → Fin n → k) (constant : ∀ x, c x 0 = 0)
    (deriv : ∀ x l i, PowerSeries.coeff i (jet x (pull l)) =
        l (V.mkQ (differentialCoeffs (c x) i))) :
    ∃ D : Pts → ℕ, {x | D x ≠ 0}.Finite ∧
      (∀ x, (∀ l, π x ^ D x ∣ germ x (pull l)) ∧
        ∃ l, ¬ π x ^ (D x + 1) ∣ germ x (pull l)) ∧
      (∑' x : commonZeros Γ (stollCurvePoints C A f) L K, D x.val) ≤
        2 * finrank k G - 2 * (n - finrank k V) ∧
      ∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ N : A.points →+ (Fin n → T), A.normalizedLog q chart N →
        commonZeros Γ (stollCurvePoints C A f) L K = commonZeros Γ (stollCurvePoints C A f) N T ∧
        (∀ x ∈ commonZeros Γ (stollCurvePoints C A f) N T,
          ExactSeriesOrder (annihilatorIdeal (Submodule.span T (N '' (Γ : Set A.points)))
            (fun i j => algebraMap k T (c x i j))) (D x + 1)) ∧
        (finrank k G = n → V = ⊥ → ∀ x ∈ commonZeros Γ (stollCurvePoints C A f) N T,
          ExactSeriesOrder (annihilatorIdeal (Submodule.span T (N '' (Γ : Set A.points)))
            (fun i j => algebraMap k T (c x i j))) 1) := by
  have faithful : Function.Injective (germ o) := by
    intro a b e
    apply Subtype.ext
    rw [← atOrigin,← atOrigin,compat,compat,e]
  obtain ⟨separate,finiteDivisor⟩ := stoll_frame_finite C hxC π irr G germ o faithful frame finite relation
  exact stoll_all_places_orders C main A f chart good Γ p hd L hn small V mem π irr G
    expand param germ separate finiteDivisor jet compat o atOrigin sections pull inj ordinary c constant deriv

end Q484.Curve

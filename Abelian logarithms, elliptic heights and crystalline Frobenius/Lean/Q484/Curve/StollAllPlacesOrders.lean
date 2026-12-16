import Q484.Curve.StollAllPlacesCount
import Q484.Curve.DVROrders
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module MvPolynomial
open scoped Classical CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [IsAlgClosed K]
    {n : ℕ} (C : Over (Spec (.of k))) [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

private theorem stoll_generic_rank_eq {T σ ι₀ : Type} [Field T] [Algebra k T] [Fintype ι₀]
    (M : Matrix (Fin n) ι₀ (MvPolynomial σ k)) {x : σ → K} {y : σ → T}
    (hx : AlgebraicIndependent k x) (hy : AlgebraicIndependent k y) :
    finrank K (columnsAt M x) = finrank T (columnsAt M y) := by
  have test (r : ℕ) : finrank K (columnsAt M x) ≤ r ↔ finrank T (columnsAt M y) ≤ r := by
    have a := generic_rank_test M hx r
    have b := generic_rank_test M hy r
    simp only [Matrix.rank_eq_finrank_span_cols] at a b
    exact a.trans b.symm
  exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)

theorem stoll_all_places_orders (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (f : C ⟶ A.variety)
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
    (germ : ∀ x : Pts, G →ₗ[k] stollStalk C x) (separate : ∀ x, Function.Injective (germ x))
    (finiteDivisor : ∀ w : G, w ≠ 0 → {x | π x ∣ germ x w}.Finite)
    (jet : Pts → G →ₗ[k] PowerSeries k)
    (compat : ∀ x w, jet x w = expand x (germ x w))
    (o : Pts) (atOrigin : ∀ w : G, jet o w = w.val)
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
  obtain ⟨r,g,F,x,_,_,hx,_,spans,all⟩ := stoll_normalized_family main chart good Γ p hd L hn
  let M := stollMatrix chart F
  have fixed : V = ⨅ y : Fin F.d → k,
      ⨅ (_ : finrank k (columnsAt M y) = finrank K (columnsAt M x)), columnsAt M y := by
    ext v
    rw [mem,← spans]
    simp only [Submodule.mem_iInf]
    exact algebraic_part_test M hx v
  have hsmall : finrank K (columnsAt M x) < Fintype.card (Fin n) := by
    unfold M
    rw [spans,Fintype.card_fin]
    exact small
  let S := commonZeros Γ (stollCurvePoints C A f) L K
  obtain ⟨D,fin,order,_,bound,_⟩ := dvr_canonical_orders M hx V fixed hsmall G
    (fun a : Pts => ↥(stollStalk C a)) π irr expand param germ separate finiteDivisor jet compat o atOrigin sections
    pull inj ordinary S c (fun a _ => constant a) (fun a _ => deriv a)
  refine ⟨D,fin,order,by simpa only [Module.finrank_pi,Fintype.card_fin] using bound,?_⟩
  intro q _ T _ _ _ _ _ _ hT N hN
  obtain ⟨_,he,y,hy,_,hs⟩ := all q T hT N hN
  have hr := stoll_generic_rank_eq M hx hy
  rw [hr] at fixed hsmall
  obtain ⟨E,_,ord,exactE,_,simple⟩ := dvr_canonical_orders M hy V fixed hsmall G
    (fun a : Pts => ↥(stollStalk C a)) π irr expand param germ separate finiteDivisor jet compat o atOrigin sections
    pull inj ordinary S c (fun a _ => constant a) (fun a _ => deriv a)
  have same : D = E := by
    funext a
    apply le_antisymm
    · by_contra! h
      obtain ⟨l,hl⟩ := (ord a).2
      exact hl ((pow_dvd_pow (π a) h).trans ((order a).1 l))
    · by_contra! h
      obtain ⟨l,hl⟩ := (order a).2
      exact hl ((pow_dvd_pow (π a) h).trans ((ord a).1 l))
  subst E
  refine ⟨he _ (stollCurvePoints C A f),?_⟩
  rw [← he _ (stollCurvePoints C A f),← hs]
  exact ⟨exactE,fun e => simple (by simpa only [Module.finrank_pi,Fintype.card_fin] using e)⟩

end Q484.Curve


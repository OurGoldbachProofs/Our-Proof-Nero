import Q484.Curve.StollFramePrincipal
import Q484.Curve.StollCanonicalRR
import Q484.Curve.StollFixedOrders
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

theorem stoll_canonical_orders (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (f : C ⟶ A.variety) (hxC : topologicalKrullDim C.left ≤ 1)
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (rank : finrank K (Submodule.span K (L '' (Γ : Set A.points))) < n)
    [Infinite Pts] [Algebra k C.left.functionField]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (G : Type) [AddCommGroup G] [Module k G] [FiniteDimensional k G]
    (expand : ∀ x : Pts, stollStalk C x →ₐ[k] PowerSeries k) (param : ∀ x, expand x (π x) = PowerSeries.X)
    (germ : ∀ x : Pts, G →ₗ[k] stollStalk C x)
    (jet : Pts → G →ₗ[k] PowerSeries k)
    (compat : ∀ x w, jet x w = expand x (germ x w))
    (R : Pts →₀ ℤ) [∀ D, FiniteDimensional k (stollSections C π irr D)]
    (rr : ∀ d, (finrank k (stollSections C π irr d) : ℤ) -
      finrank k (stollSections C π irr (R-d)) =
      stollDegree d + 1 - finrank k (stollSections C π irr R))
    (E : G ≃ₗ[k] stollSections C π irr R)
    (a : Pts → C.left.functionFieldˣ)
    (relation : ∀ x w, algebraMap (stollStalk C x) C.left.functionField (germ x w) =
      (a x).val * (E w).val)
    (ord : ∀ x, stollPrincipal C hxC π irr (a x) x = R x)
    (pull : Module.Dual k ((Fin n → k) ⧸ (stollFixed A Γ L)) →ₗ[k] G) (inj : Function.Injective pull)
    (c : Pts → ℕ → Fin n → k) (constant : ∀ x, c x 0 = 0)
    (deriv : ∀ x l i, PowerSeries.coeff i (jet x (pull l)) =
        l ((stollFixed A Γ L).mkQ (differentialCoeffs (c x) i))) :
    ∃ D : Pts → ℕ, {x | D x ≠ 0}.Finite ∧
      (∀ x, (∀ l, π x ^ D x ∣ germ x (pull l)) ∧
        ∃ l, ¬ π x ^ (D x + 1) ∣ germ x (pull l)) ∧
      (∑' x : commonZeros Γ (stollCurvePoints C A f) L K, D x.val) ≤
        2 * finrank k G - 2 * (n - finrank k (stollFixed A Γ L)) ∧
      ∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ N : A.points →+ (Fin n → T), A.normalizedLog q chart N →
        commonZeros Γ (stollCurvePoints C A f) L K = commonZeros Γ (stollCurvePoints C A f) N T ∧
        (∀ x ∈ commonZeros Γ (stollCurvePoints C A f) N T,
          ExactSeriesOrder (annihilatorIdeal (Submodule.span T (N '' (Γ : Set A.points)))
            (fun i j => algebraMap k T (c x i j))) (D x + 1)) ∧
        (finrank k G = n → stollFixed A Γ L = ⊥ → ∀ x ∈ commonZeros Γ (stollCurvePoints C A f) N T,
          ExactSeriesOrder (annihilatorIdeal (Submodule.span T (N '' (Γ : Set A.points)))
            (fun i j => algebraMap k T (c x i j))) 1) := by
  let V := stollFixed A Γ L
  have dim := (stoll_tangent_rank (stollFixed A Γ L) (Submodule.span K (L '' (Γ : Set A.points))) (fun _ h => h)).trans_lt rank
  have dual := (Module.finBasis k ((Fin n → k) ⧸ V)).toDualEquiv.finrank_eq
  have q := V.finrank_quotient_add_finrank
  rw [Module.finrank_pi,Fintype.card_fin] at q
  change finrank k V < n at dim
  haveI : Nontrivial (Module.Dual k ((Fin n → k) ⧸ V)) :=
    Module.finrank_pos_iff.mp (by omega : 0 < finrank k (Module.Dual k ((Fin n → k) ⧸ V)))
  obtain ⟨l,hl⟩ := exists_ne (0 : Module.Dual k ((Fin n → k) ⧸ V))
  have hw : pull l ≠ 0 := fun h => hl (inj (h.trans (map_zero pull).symm))
  obtain ⟨sep,finite⟩ := stollFramePrincipal C hxC π irr R G E germ a relation ord
  obtain ⟨o,ho⟩ := Infinite.exists_notMem_finset (finite _ hw).toFinset
  have faithful : Function.Injective (jet o) := by
    intro u v h
    apply sep o
    apply dvr_expansion_injective (irr o) (expand o) (param o)
    rwa [← compat,← compat]
  have ordinary : PowerSeries.coeff 0 (jet o (pull l)) ≠ 0 := by
    intro h
    apply ho
    apply (finite _ hw).mem_toFinset.mpr
    change π o ∣ germ o (pull l)
    rw [← pow_one (π o), dvr_vanishing_iff (irr o) (expand o) (param o)]
    intro i hi
    have : i = 0 := by omega
    rwa [this,← compat]
  let H := LinearMap.range (jet o)
  let e : G ≃ₗ[k] H := LinearEquiv.ofInjective (jet o) faithful
  let g := fun x => (germ x).comp e.symm.toLinearMap
  let J := fun x => (jet x).comp e.symm.toLinearMap
  have hc (x : Pts) (w : H) : J x w = expand x (g x w) := compat x (e.symm w)
  have he (w : H) : J o w = w.val := congrArg Subtype.val (e.apply_symm_apply w)
  have hr (x : Pts) (w : H) : algebraMap (stollStalk C x) C.left.functionField (g x w) =
      (a x).val * ((e.symm.trans E) w).val := relation x (e.symm w)
  have sec := stollCanonicalRR C hxC π irr R rr H (e.symm.trans E) expand param g J hc a hr ord o he
  obtain ⟨sep',fin'⟩ := stollFramePrincipal C hxC π irr R H (e.symm.trans E) g a hr ord
  let P := e.toLinearMap.comp pull
  have eq (x : Pts) (l') : g x (P l') = germ x (pull l') :=
    congrArg (germ x) (e.symm_apply_apply _)
  have hder (x : Pts) (l') (i : ℕ) : PowerSeries.coeff i (J x (P l')) =
      l' (V.mkQ (differentialCoeffs (c x) i)) := by
    rw [hc,eq,← compat]
    exact deriv x l' i
  have result := stoll_all_places_orders C main A f chart good Γ p hd L hn
    rank (stollFixed A Γ L) (fun _ => Iff.rfl) π irr H
    expand param g sep' fin' J hc o he sec P (e.injective.comp inj)
    ⟨l,ordinary⟩ c constant hder
  simp only [eq,← e.finrank_eq] at result
  exact result

end Q484.Curve

import Q484.Curve.StollIrreducible
import Q484.Curve.StollGeneratedPull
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

attribute [local instance] schemePointZariski pointZariski sectionAlgebra
noncomputable def stollFormalPrimitive {G : Submodule k (PowerSeries k)}
    (φ : Module.Dual k (Fin n → k) →ₗ[k] G) (jet : G →ₗ[k] PowerSeries k) :
    ℕ → Fin n → k
  | 0 => 0
  | i+1 => ((i+1 : ℕ) : k)⁻¹ • (fun j => PowerSeries.coeff i (jet (φ (LinearMap.proj j))))

theorem stollFormalPrimitive_deriv {G : Submodule k (PowerSeries k)}
    (φ : Module.Dual k (Fin n → k) →ₗ[k] G) (jet : G →ₗ[k] PowerSeries k)
    (l : Module.Dual k (Fin n → k)) (i : ℕ) :
    PowerSeries.coeff i (jet (φ l)) = l (differentialCoeffs (stollFormalPrimitive φ jet) i) := by
  let w : Fin n → k := fun j => PowerSeries.coeff i (jet (φ (LinearMap.proj j)))
  have hw : differentialCoeffs (stollFormalPrimitive φ jet) i = w := by
    change (i+1) • (((i+1 : ℕ) : k)⁻¹ • w) = w
    rw [← Nat.cast_smul_eq_nsmul k,smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))]
  rw [hw]
  have decomp (v : Fin n → k) : v = ∑ j, v j • (Pi.single j (1 : k) : Fin n → k) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have eq : l = ∑ j, l (Pi.single j 1) • (LinearMap.proj j : Module.Dual k (Fin n → k)) := by
    apply LinearMap.ext
    intro v
    calc
      l v = ∑ j, v j • l (Pi.single j 1) := by
        exact (congrArg l (decomp v)).trans (by rw [map_sum]; simp only [map_smul])
      _ = _ := by simp [LinearMap.sum_apply,mul_comm]
  conv_lhs => rw [eq]
  conv_rhs => rw [decomp w]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem stoll_generated_orders (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (f : C ⟶ A.variety) (hxC : topologicalKrullDim C.left ≤ 1)
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ Γ)] (rank : finrank ℚ (TensorProduct ℤ ℚ Γ) < n)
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
    (ha : IsAffineOpen chart.U)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      (Additive.ofMul (z.1 ≫ f) : A.points) - Additive.ofMul (z.2 ≫ f)) : Set A.points))
    {M : Type} [Field M] [Algebra k M] (U : C.left.Opens) [Nonempty U] [IsDomain Γ(C.left,U)]
    [Algebra Γ(C.left,U) M] [IsFractionRing Γ(C.left,U) M] [IsScalarTower k Γ(C.left,U) M]
    (t : Γ(C.left,U)) (δ : Derivation k M M) (hu : δ (algebraMap Γ(C.left,U) M t) = 1)
    (φ : Module.Dual k (Fin n → k) →ₗ[k] G)
    (generic : G →ₗ[k] Module.Dual M (Derivation k M M))
    (hdiff : IsMapDifferential C U t A chart f (generic.comp φ))
    (ordinary : ∃ l, PowerSeries.coeff 0 (stollQuotientPull (stollFixed A Γ L) φ l).val ≠ 0)
    : let c := fun x => stollFormalPrimitive φ (jet x)
    ∃ D : Pts → ℕ, {x | D x ≠ 0}.Finite ∧
      (∀ x, (∀ l, π x ^ D x ∣ germ x (stollQuotientPull (stollFixed A Γ L) φ l)) ∧
        ∃ l, ¬ π x ^ (D x + 1) ∣ germ x (stollQuotientPull (stollFixed A Γ L) φ l)) ∧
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
  letI := stoll_variety_irreducible A
  letI : AlgebraicGeometry.IsReduced A.variety.left := reduced_smooth_scheme A.variety.hom
  letI : AlgebraicGeometry.IsIntegral A.variety.left := isIntegral_of_irreducibleSpace_of_isReduced _
  have hi := generatingPullInjective p K C U t δ hu A chart good ha f gen (generic.comp φ) hdiff
  exact stoll_fixed_orders C main A f hxC chart good Γ p hd L hn rank
    π irr G expand param germ o frame finite relation jet compat atOrigin sections
    (stollQuotientPull (stollFixed A Γ L) φ)
    (stollQuotientPull_injective (stollFixed A Γ L) φ generic hi) ordinary (fun x => stollFormalPrimitive φ (jet x)) (fun _ => rfl)
    (fun x l i => stollFormalPrimitive_deriv φ (jet x) ((stollFixed A Γ L).mkQ.dualMap l) i)

end Q484.Curve

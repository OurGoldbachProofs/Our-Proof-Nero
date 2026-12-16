import Q484.Curve.StollGeneratedOrders
import Q484.Curve.HighFactors

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module MvPolynomial
open scoped Classical CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski sectionAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [IsAlgClosed K]
    {n : ℕ}

theorem stollFixedHigh (A : AbelianVariety k) (Γ : AddSubgroup A.points)
    (L : A.points →+ (Fin n → K)) {I : Type} (d r : I → ℕ)
    (split : (Fin n → k) ≃ₗ[k] (∀ i, Fin (d i) → k))
    (W : ∀ i, Submodule K (Fin (d i) → K))
    (compare : ∀ v, v ∈ stollFixed A Γ L ↔ ∀ i, algebraMap k K ∘ split v i ∈ W i)
    (stable : ∀ i (σ : k ≃ₐ[ℚ] k) (v : Fin (d i) → k),
      algebraMap k K ∘ v ∈ W i → algebraMap k K ∘ (σ ∘ v) ∈ W i)
    (rank : ∀ i, finrank K (W i) = min (r i) (d i))
    (project : ∀ i (v : Fin (d i) → k), v ≠ 0 →
      (∃ q : Fin (d i) → ℚ, v = algebraMap ℚ k ∘ q) →
      finrank K ((W i).map (Submodule.span K {algebraMap k K ∘ v}).mkQ) =
        min (r i) (d i - 1)) :
    (stollFixed A Γ L).map split.toLinearMap = factorSpace k (fun i => Fin (d i)) {i | d i ≤ r i} ∧
    ((∀ i, r i < d i) → stollFixed A Γ L = ⊥) := by
  letI : IsAlgClosure ℚ k := ⟨inferInstance, inferInstance⟩
  letI : IsGalois ℚ k := by infer_instance
  have fixed (z : k) (hz : ∀ σ : k ≃ₐ[ℚ] k, σ z = z) : ∃ q : ℚ, algebraMap ℚ k q = z := by
    change z ∈ (⊥ : IntermediateField ℚ k)
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ k),
      IntermediateField.mem_fixedField_iff]
    exact fun σ _ => hz σ
  let U (i : I) : Submodule k (Fin (d i) → k) :=
    (W i).restrictScalars k |>.comap
      ({ toFun := fun v => algebraMap k K ∘ v
         map_add' := by intro x y; ext j; simp
         map_smul' := by intro a x; ext j; simp [Algebra.smul_def] } :
        (Fin (d i) → k) →ₗ[k] (Fin (d i) → K))
  have hz (i : I) (hi : r i < d i) : U i = ⊥ := by
    apply low_factor_zero fixed (U i) (W i) (r i) (stable i) (fun _ => Iff.rfl)
    · simpa only [Fintype.card_fin] using rank i
    · simpa only [Fintype.card_fin] using project i
    · simpa only [Fintype.card_fin] using hi
  have zero (v) (hv : v ∈ stollFixed A Γ L) (i) (hi : r i < d i) : split v i = 0 := by
    have h : split v i ∈ U i := (compare v).mp hv i
    rw [hz i hi] at h
    exact h
  constructor
  · ext v
    constructor
    · rintro ⟨y,hy,rfl⟩ i hi
      exact zero y hy i (lt_of_not_ge hi)
    · intro hv
      obtain ⟨x,rfl⟩ := split.surjective v
      refine ⟨x,(compare x).mpr ?_,rfl⟩
      intro i
      by_cases hi : d i ≤ r i
      · have full : W i = ⊤ := by
          apply Submodule.eq_of_le_of_finrank_eq le_top
          rw [rank,min_eq_right hi,finrank_top,Module.finrank_pi,Fintype.card_fin]
        rw [full]
        exact Submodule.mem_top
      · change split x i ∈ U i
        rw [hv i hi]
        exact (U i).zero_mem
  · intro low
    apply bot_unique
    intro v hv
    change v = 0
    apply split.injective
    rw [map_zero]
    exact funext fun i => zero v hv i (low i)

private theorem stollJacobianRankEq {T σ ι₀ : Type} [Field T] [Algebra k T] [Fintype ι₀]
    (M : Matrix (Fin n) ι₀ (MvPolynomial σ k)) {x : σ → K} {y : σ → T}
    (hx : AlgebraicIndependent k x) (hy : AlgebraicIndependent k y) :
    finrank K (columnsAt M x) = finrank T (columnsAt M y) := by
  have test (r : ℕ) : finrank K (columnsAt M x) ≤ r ↔ finrank T (columnsAt M y) ≤ r := by
    have a := generic_rank_test M hx r
    have b := generic_rank_test M hy r
    simp only [Matrix.rank_eq_finrank_span_cols] at a b
    exact a.trans b.symm
  exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)

variable (C : Over (Spec (.of k))) [IsIntegral C.left] [IsProper C.hom]
local notation "Pts" => (fieldSource k ⟶ C)

theorem stollJacobianSimple (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (f : C ⟶ A.variety)
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (G : Submodule k (PowerSeries k)) [FiniteDimensional k G] (dim : finrank k G = n)
    (jet : Pts → G →ₗ[k] PowerSeries k)
    (free : ∀ x, ∃ w : G, PowerSeries.coeff 0 (jet x w) ≠ 0)
    (ha : IsAffineOpen chart.U)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      (Additive.ofMul (z.1 ≫ f) : A.points) - Additive.ofMul (z.2 ≫ f)) : Set A.points))
    {M : Type} [Field M] [Algebra k M] (U : C.left.Opens) [Nonempty U] [IsDomain Γ(C.left,U)]
    [Algebra Γ(C.left,U) M] [IsFractionRing Γ(C.left,U) M] [IsScalarTower k Γ(C.left,U) M]
    (t : Γ(C.left,U)) (δ : Derivation k M M) (hu : δ (algebraMap Γ(C.left,U) M t) = 1)
    (φ : Module.Dual k (Fin n → k) →ₗ[k] G)
    (generic : G →ₗ[k] Module.Dual M (Derivation k M M))
    (hdiff : IsMapDifferential C U t A chart f (generic.comp φ))
    : Function.Bijective φ ∧
    (stollFixed A Γ L = ⊥ →
      ∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ N : A.points →+ (Fin n → T), A.normalizedLog q chart N →
        commonZeros Γ (stollCurvePoints C A f) L K = commonZeros Γ (stollCurvePoints C A f) N T ∧
        ∀ x ∈ commonZeros Γ (stollCurvePoints C A f) N T,
          ExactSeriesOrder (annihilatorIdeal (Submodule.span T (N '' (Γ : Set A.points)))
            (fun i j => algebraMap k T (stollFormalPrimitive φ (jet x) i j))) 1) := by
  letI := stoll_variety_irreducible A
  letI : AlgebraicGeometry.IsReduced A.variety.left := reduced_smooth_scheme A.variety.hom
  letI : AlgebraicGeometry.IsIntegral A.variety.left := isIntegral_of_irreducibleSpace_of_isReduced _
  have hi := generatingPullInjective p K C U t δ hu A chart good ha f gen (generic.comp φ) hdiff
  have hinj : Function.Injective φ := fun _ _ h => hi (congrArg generic h)
  have he : finrank k (Module.Dual k (Fin n → k)) = finrank k G := by
    rw [← (Module.finBasis k (Fin n → k)).toDualEquiv.finrank_eq,dim,finrank_pi,Fintype.card_fin]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ) he).mp hinj
  refine ⟨⟨hinj,sur⟩,?_⟩
  intro bot q _ T _ _ _ _ _ _ hT N hN
  obtain ⟨r,g,B,x,_,_,hx,_,spans,all⟩ := stoll_normalized_family main chart good Γ p hd L hn
  obtain ⟨_,heq,y,hy,_,hs⟩ := all q T hT N hN
  refine ⟨heq _ (stollCurvePoints C A f),?_⟩
  intro z _
  let c := stollFormalPrimitive φ (jet z)
  apply annihilator_ideal_order
  rw [annihilator_order_iff]
  constructor
  · intro i h
    have h0 : i = 0 := by omega
    subst i
    have first : (fun j => algebraMap k T (stollFormalPrimitive φ (jet z) 0 j)) = 0 := by
      funext j
      simp [stollFormalPrimitive]
    rw [first]
    exact Submodule.zero_mem _

  · intro h
    have hm : c 1 ∈ stollFixed A Γ L := by
      change (fun j => algebraMap k K (c 1 j)) ∈ Submodule.span K (L '' (Γ : Set A.points))
      rw [← spans,algebraic_part_test _ hx,stollJacobianRankEq _ hx hy,← algebraic_part_test _ hy,hs]
      exact h
    rw [bot] at hm
    have hz : c 1 = 0 := hm
    obtain ⟨w,hw⟩ := free z
    obtain ⟨l,rfl⟩ := sur w
    apply hw
    rw [stollFormalPrimitive_deriv]
    change l (1 • c 1) = 0
    rw [hz,smul_zero,map_zero]

theorem stollJacobianFactors (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (f : C ⟶ A.variety)
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (G : Submodule k (PowerSeries k)) [FiniteDimensional k G] (dim : finrank k G = n)
    (jet : Pts → G →ₗ[k] PowerSeries k)
    (free : ∀ x, ∃ w : G, PowerSeries.coeff 0 (jet x w) ≠ 0)
    (ha : IsAffineOpen chart.U)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      (Additive.ofMul (z.1 ≫ f) : A.points) - Additive.ofMul (z.2 ≫ f)) : Set A.points))
    {M : Type} [Field M] [Algebra k M] (U : C.left.Opens) [Nonempty U] [IsDomain Γ(C.left,U)]
    [Algebra Γ(C.left,U) M] [IsFractionRing Γ(C.left,U) M] [IsScalarTower k Γ(C.left,U) M]
    (t : Γ(C.left,U)) (δ : Derivation k M M) (hu : δ (algebraMap Γ(C.left,U) M t) = 1)
    (φ : Module.Dual k (Fin n → k) →ₗ[k] G)
    (generic : G →ₗ[k] Module.Dual M (Derivation k M M))
    (hdiff : IsMapDifferential C U t A chart f (generic.comp φ))
    {I : Type} (d r : I → ℕ)
    (split : (Fin n → k) ≃ₗ[k] (∀ i, Fin (d i) → k))
    (W : ∀ i, Submodule K (Fin (d i) → K))
    (compare : ∀ v, v ∈ stollFixed A Γ L ↔ ∀ i, algebraMap k K ∘ split v i ∈ W i)
    (stable : ∀ i (σ : k ≃ₐ[ℚ] k) (v : Fin (d i) → k),
      algebraMap k K ∘ v ∈ W i → algebraMap k K ∘ (σ ∘ v) ∈ W i)
    (rank : ∀ i, finrank K (W i) = min (r i) (d i))
    (project : ∀ i (v : Fin (d i) → k), v ≠ 0 →
      (∃ q : Fin (d i) → ℚ, v = algebraMap ℚ k ∘ q) →
      finrank K ((W i).map (Submodule.span K {algebraMap k K ∘ v}).mkQ) =
        min (r i) (d i - 1)) :
    (stollFixed A Γ L).map split.toLinearMap = factorSpace k (fun i => Fin (d i)) {i | d i ≤ r i} ∧
    Function.Bijective φ ∧
    ((∀ i, r i < d i) →
      ∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ N : A.points →+ (Fin n → T), A.normalizedLog q chart N →
        commonZeros Γ (stollCurvePoints C A f) L K = commonZeros Γ (stollCurvePoints C A f) N T ∧
        ∀ x ∈ commonZeros Γ (stollCurvePoints C A f) N T,
          ExactSeriesOrder (annihilatorIdeal (Submodule.span T (N '' (Γ : Set A.points)))
            (fun i j => algebraMap k T (stollFormalPrimitive φ (jet x) i j))) 1) := by
  obtain ⟨eq,bot⟩ := stollFixedHigh A Γ L d r split W compare stable rank project
  obtain ⟨bij,simple⟩ := stollJacobianSimple C main A f chart good Γ p hd L hn G dim jet free
    ha gen U t δ hu φ generic hdiff
  exact ⟨eq,bij,fun low => simple (bot low)⟩

end Q484.Curve

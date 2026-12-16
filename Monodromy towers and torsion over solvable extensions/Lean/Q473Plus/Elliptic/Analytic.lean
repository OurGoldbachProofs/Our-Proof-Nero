import Q473Plus.Elliptic.Bounded
import Q473Plus.Elliptic.Density
noncomputable section
namespace Q473Plus.Elliptic
open Q473Plus.Exact Filter
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem analytic [CompactSpace G] (A : AbelianVariety K)
    (E : LayerCoordinates p (Fin 2) A.Points) [∀ n, Finite (PrimaryTower A p n)]
    (N : ℕ) (B D : ℕ → Subgroup G) (e n : ℕ) (hn : 0 < n)
    (start : B n ≤ D 0)
    (lombardo : ∀ k, 0 < k → B (2*k + 2*e) ≤ ⁅B k,B k⁆)
    (derived : ∀ j, D (j+1) = (⁅D j,D j⁆ : Subgroup G).topologicalClosure)
    (ρ : G → Matrix (Fin 2) (Fin 2) ℚ_[p])
    (principal : ∀ k : ℕ, 0 < k → ∀ X : Matrix (Fin 2) (Fin 2) ℚ_[p],
      (∀ i j, ‖X i j‖ ≤ 1) → (1 + (p : ℚ_[p])^k • X).det = 1 →
      ∃ g ∈ B k, ρ g = 1 + (p : ℚ_[p])^k • X)

    (I : Ideal ℤ_[p]) (small : I ≤ Ring.jacobson ℤ_[p])
    (log : G → Triple ℚ_[p]) (defn : log = logCoordinates ∘ ρ)
    (cont : Continuous log) (unit : log 1 = 0) (inv : ∀ x, log x⁻¹ = - log x)
    (T : ℕ → Submodule ℤ_[p] (Triple ℚ_[p]))
    (eq : ∀ j, T j = bracketSpan (bracket ℤ_[p]) (logs ρ (D j)))

    (prod : ∀ j x y, log x ∈ T j → log y ∈ T j → log (x*y) - (log x + log y) ∈ T j)
    (comm : ∀ j, ∀ x ∈ D j, ∀ y ∈ D j,
      bracket ℤ_[p] (log x) (log y) - log ⁅x,y⁆ ∈ I • T j)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]))
    (ident : H = (LayerCoordinates.representation (Gal K) E).range)
    (ι : ∀ j, Subgroup.derivedSeries H (N+j) → G)
    (dense : ∀ j, closure (Set.range (ι j)) = (D j : Set G))
    (u : ∀ j, Subgroup.derivedSeries H (N+j) →
      (Fin 2 → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin 2 → ℤ_[p]))
    (factor : ∀ j g w, evaluate w (log (ι j g)) =
      integralInclusion (integralTranspose H (N+j) g (u j g w) - u j g w)) :
    (∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
      (∀ j, Monotone (a j)) ∧ (∀ i, Function.Periodic (b i) 2) ∧
      ∀ᶠ j in atTop, Nonempty (PrimaryTower A p j ≃+ (∀ i, ZMod (p ^ a j i))) ∧
        ∀ i, (a j i : ℚ) = r i * 2^j + b i j) ∧
    Two (fun j => Real.log (Nat.card (PrimaryTower A p j))) := by
  subst log
  letI : ContinuousSMul ℤ_[p] ℚ_[p] := by
    constructor
    change Continuous (fun x : ℤ_[p] × ℚ_[p] => (x.1 : ℚ_[p]) * x.2)
    exact (continuous_subtype_val.comp continuous_fst).mul continuous_snd
  letI : ContinuousSMul ℤ_[p] (Triple ℚ_[p]) := by
    constructor
    change Continuous (fun x : ℤ_[p] × Triple ℚ_[p] =>
      (x.1 • x.2.1,x.1 • x.2.2.1,x.1 • x.2.2.2))
    fun_prop
  have fg (j : ℕ) : (logs ρ (D j)).FG :=
    compact_fg _ cont _ (Set.image_subset_range _ _)
  have finite (j : ℕ) : (T j).FG := by
    rw [eq j]
    exact bracket_fg _ (fg j)
  refine deep A E N B D e n hn start lombardo derived ρ principal (fg 0) I small _ rfl
    cont unit inv T eq (fun j => (Submodule.isCompact_of_fg (finite j)).isClosed)
    finite prod comm ?_
  intro j
  rw [← ident]
  apply image_dense H (N+j) ρ (D j) (ι j) (dense j) cont _ (u j) (factor j)
  apply IsCompact.isClosed
  apply Submodule.isCompact_of_fg
  apply compact_fg _ cont
  rintro _ ⟨g,rfl⟩
  exact ⟨ι j g,rfl⟩

end Q473Plus.Elliptic

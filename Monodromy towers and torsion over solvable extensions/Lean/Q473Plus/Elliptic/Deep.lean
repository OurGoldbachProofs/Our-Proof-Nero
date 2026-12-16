import Q473Plus.Elliptic.Logarithm
import Q473Plus.Elliptic.Boundary
import Q473Plus.Exact.ClosedBracket

noncomputable section
namespace Q473Plus.Elliptic
open Q473Plus.Exact Filter
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def logs (ρ : G → Matrix (Fin 2) (Fin 2) ℚ_[p]) (H : Subgroup G) :=
  Submodule.span ℤ_[p] ((logCoordinates ∘ ρ) '' (H : Set G))

theorem deep (A : AbelianVariety K)
    (E : LayerCoordinates p (Fin 2) A.Points) [∀ n, Finite (PrimaryTower A p n)]
    (N : ℕ) (B D : ℕ → Subgroup G) (e n : ℕ) (hn : 0 < n)
    (start : B n ≤ D 0)
    (lombardo : ∀ k, 0 < k → B (2*k + 2*e) ≤ ⁅B k,B k⁆)
    (derived : ∀ j, D (j+1) = (⁅D j,D j⁆ : Subgroup G).topologicalClosure)
    (ρ : G → Matrix (Fin 2) (Fin 2) ℚ_[p])
    (principal : ∀ k : ℕ, 0 < k → ∀ X : Matrix (Fin 2) (Fin 2) ℚ_[p],
      (∀ i j, ‖X i j‖ ≤ 1) → (1 + (p : ℚ_[p])^k • X).det = 1 →
      ∃ g ∈ B k, ρ g = 1 + (p : ℚ_[p])^k • X)
    (fg : (logs ρ (D 0)).FG)
    (I : Ideal ℤ_[p]) (small : I ≤ Ring.jacobson ℤ_[p])
    (log : G → Triple ℚ_[p]) (defn : log = logCoordinates ∘ ρ)
    (cont : Continuous log) (unit : log 1 = 0) (inv : ∀ x, log x⁻¹ = - log x)
    (T : ℕ → Submodule ℤ_[p] (Triple ℚ_[p]))
    (eq : ∀ j, T j = bracketSpan (bracket ℤ_[p]) (logs ρ (D j)))
    (closed : ∀ j, IsClosed (T j : Set (Triple ℚ_[p]))) (finite : ∀ j, (T j).FG)
    (prod : ∀ j x y, log x ∈ T j → log y ∈ T j → log (x*y) - (log x + log y) ∈ T j)
    (comm : ∀ j, ∀ x ∈ D j, ∀ y ∈ D j,
      bracket ℤ_[p] (log x) (log y) - log ⁅x,y⁆ ∈ I • T j)
    (image : ∀ j, (integralCoinvariants
      (LayerCoordinates.representation (Gal K) E).range (N+j)).map integralInclusion =
        act (logs ρ (D j))) :
    (∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
      (∀ j, Monotone (a j)) ∧ (∀ i, Function.Periodic (b i) 2) ∧
      ∀ᶠ j in atTop, Nonempty (PrimaryTower A p j ≃+ (∀ i, ZMod (p ^ a j i))) ∧
        ∀ i, (a j i : ℚ) = r i * 2^j + b i j) ∧
    Two (fun j => Real.log (Nat.card (PrimaryTower A p j))) := by
  subst log
  have full := principalLogFull B D e n hn start lombardo
    (fun j => by rw [derived j]; exact Subgroup.le_topologicalClosure _) ρ principal
  have recur (j : ℕ) : logs ρ (D (j+1)) = bracketSpan (bracket ℤ_[p]) (logs ρ (D j)) := by
    rw [derived j,← eq j]
    exact closedDerivedBracket _ _ (D j) I small cont unit inv (T j) (eq j)
      (closed j) (finite j) (prod j) (comm j)
  apply boundary A E
  right
  refine ⟨fun j => logs ρ (D (j-N)),N,?_,by simpa using fg,fun j _ => full (j-N),?_⟩
  · intro j hj
    dsimp only
    rw [show j+1-N = j-N+1 by omega]
    exact recur _
  · intro j hj
    simpa only [Nat.add_sub_of_le hj] using image (j-N)

end Q473Plus.Elliptic

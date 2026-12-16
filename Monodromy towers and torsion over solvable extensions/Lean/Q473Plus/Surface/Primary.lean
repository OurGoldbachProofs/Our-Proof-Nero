import Q473.Variety.FieldStatements
import Q473Plus.FiniteFromIndex
import Q473Plus.ActualCoordinates
import Q473Plus.Surface.Principal
import Q473Plus.Surface.Selected
import Q473Plus.Surface.BracketExponential

namespace Q473Plus.Surface
open QuadraticAlgebra Matrix Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Q473Plus.Exact Q473Plus.Lie

variable {p q : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem surface_primary_of_index (analytic : Q473.ModelBridge.GeometricUniformisation)
    (A : AbelianVariety K) (B : LayerCoordinates p (Fin 4) A.Points)
    (h n : ℕ) (eq : (integralCoinvariants
      (LayerCoordinates.representation (Gal K) B).range h).toAddSubgroup.index = p^n) :
    Nat.card (PrimaryTower A p h) = p^n := by
  have tors (k : ℕ) (hk : 0 < k) : Finite (division A.Points k) := by
    obtain ⟨ι,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
    exact (A.division_card_eq ι e k hk).1
  letI : Finite (PrimaryTower A p h) := finite_from_index A B tors h
    (eq.symm ▸ (pow_ne_zero n (Fact.out : p.Prime).ne_zero))
  exact (primary_index A B h).trans eq

theorem principal_primary (analytic : Q473.ModelBridge.GeometricUniformisation) {D : ℤ_[p]} (hp : 2 < p) (hD : IsUnit D) :
    ∃ x : QuadraticAlgebra ℤ_[p] D 0, (p : ℤ_[p]) ∣ x.im ∧
    ∀ L r h : ℕ, 2 ≤ L → 0 < h → 4*L+3 ≤ r →
    ∀ (A : AbelianVariety K) (B : LayerCoordinates p (Fin 4) A.Points)

      (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) 1 (-p))
      (log : Subgroup.derivedSeries (LayerCoordinates.representation (Gal K) B).range h →
        Matrix (Fin 4) (Fin 4) ℤ_[p]),
    Submodule.span ℤ_[p] (Set.range log) =
      layer (matBracket ℤ_[p]) (scaledF D ((p : ℤ_[p])^L) p x.re x.im p r) h →
    (∀ i X, ∃ f : ℕ → Fin 4 → ℤ_[p],
      HasSum f ((E (integralTranspose (LayerCoordinates.representation (Gal K) B).range h i X
        - X)).val - log i *ᵥ (E X).val) ∧
      ∀ n : ℕ, (Nat.factorial (n+2) : ℤ_[p]) • f n = (log i)^(n+2) *ᵥ (E X).val) →
    Nat.card (PrimaryTower A p h) =
      p^(4*r*2^h-7*L+1+correction p L h) := by
  obtain ⟨x,dvd,H⟩ := principal_lattices hp hD
  refine ⟨x,dvd,?_⟩
  intro L r h hL hh hr
  obtain ⟨layers,idx⟩ := H L r hL (by omega)
  intro A B E log span expansion
  have hj : 4*L+3 ≤ r*2^h := hr.trans (Nat.le_mul_of_pos_right r (by positivity))
  rw [layers h] at span
  apply surface_primary_of_index analytic A B h
  exact (surface_index_exp A B h D p _ _ _ _ L _ hj E log span expansion).trans (idx h hh)

theorem selected_primary (analytic : Q473.ModelBridge.GeometricUniformisation) (hp : selectedPrime q p) (hq : 2 ≤ q) :
    ∃ (D : ℤ_[p]) (x : quadOrder D), IsUnit D ∧
    ∀ a L r h : ℕ, 4*L+3 ≤ r →
    let v := 1 + star (x^(2^a))
    IsUnit v.norm ∧
    ∀ (A : AbelianVariety K) (B : LayerCoordinates p (Fin 4) A.Points)

      (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v.re v.im)
      (log : Subgroup.derivedSeries (LayerCoordinates.representation (Gal K) B).range h →
        Matrix (Fin 4) (Fin 4) ℤ_[p]),
    Submodule.span ℤ_[p] (Set.range log) =
      layer (matBracket ℤ_[p]) (scaledF D ((p : ℤ_[p])^L) 1 x.re x.im p r) h →
    (∀ i X, ∃ f : ℕ → Fin 4 → ℤ_[p],
      HasSum f ((E (integralTranspose (LayerCoordinates.representation (Gal K) B).range h i X
        - X)).val - log i *ᵥ (E X).val) ∧
      ∀ n : ℕ, (Nat.factorial (n+2) : ℤ_[p]) • f n = (log i)^(n+2) *ᵥ (E X).val) →
    Nat.card (PrimaryTower A p h) =
      p^(4*r*2^h-6*L+(if h ≡ a [MOD q] then L else 0)) := by
  obtain ⟨D,x,hD,H⟩ := selected_lattices hp hq
  refine ⟨D,x,hD,?_⟩
  intro a L r h hr
  dsimp only
  obtain ⟨hv,layers,idx⟩ := H a L r (by omega)
  refine ⟨hv,?_⟩
  intro A B E log span expansion
  have hj : 4*L+3 ≤ r*2^h := hr.trans (Nat.le_mul_of_pos_right r (by positivity))
  rw [layers h] at span
  apply surface_primary_of_index analytic A B h
  exact (surface_index_exp A B h D 1 _ _ _ _ L _ hj E log span expansion).trans (idx h)

end Q473Plus.Surface



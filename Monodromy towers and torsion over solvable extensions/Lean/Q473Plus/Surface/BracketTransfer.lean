import Q473Plus.Surface.BracketCoinvariants
import Q473Plus.Surface.BracketDerived

namespace Q473Plus.Surface
open Matrix Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    {G : Type*} [Group G] [TopologicalSpace G]

theorem frame_log_factor {D t v w : ℤ_[p]}
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D t v w)
    (A : Module.End ℤ_[p] (Fin 4 → ℤ_[p]))
    (M : Matrix (Fin 4) (Fin 4) ℤ_[p]) (hm : ∀ x : surfaceP D t v w, M *ᵥ x.val ∈ surfaceP D t v w)
    (U : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin 4 → ℤ_[p]))
    (factor : ∀ X, A X - X = frameAction E M hm (U X)) (X : Fin 4 → ℤ_[p]) :
    (E (A X-X)).val = M *ᵥ (E (U X)).val := by
  rw [factor,frameAction_eq]

theorem primary_surface_dense (A : AbelianVariety K)
    (B : LayerCoordinates p (Fin 4) A.Points) (h : ℕ) [Finite (PrimaryTower A p h)]
    (D c a b v w : ℤ_[p]) (L j m : ℕ)
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v w)
    (H : Subgroup G) (log : G → Matrix (Fin 4) (Fin 4) ℤ_[p]) (cont : Continuous log)
    (ι : Subgroup.derivedSeries (LayerCoordinates.representation (Gal K) B).range h → G)
    (dense : closure (Set.range ι) = (H : Set G))
    (U : Subgroup.derivedSeries (LayerCoordinates.representation (Gal K) B).range h →
      (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin 4 → ℤ_[p]))
    (span : Submodule.span ℤ_[p] (log '' (H : Set G)) =
      scaledF D ((p : ℤ_[p])^L) c a b (p : ℤ_[p]) j)
    (factor : ∀ i X, (E (integralTranspose (LayerCoordinates.representation (Gal K) B).range h i X
      - X)).val = log (ι i) *ᵥ (E (U i X)).val)
    (hu : IsUnit (v^2-D*w^2)) (hj : 4*L ≤ j)
    (hm : Nat.card ((Fin 4 → ℤ_[p]) ⧸ surfaceProduct D ((p : ℤ_[p])^L) c a b v w) = p^m) :
    Nat.card (PrimaryTower A p h) = p^(4*j+m-8*L) :=
  (primary_surface_relative A B h D c a b v w L j E (log ∘ ι) U
    ((surface_log_dense log cont H ι dense).trans span) factor).trans
      (surface_relative_index p D c a b v w L j m hu hj hm)

end Q473Plus.Surface

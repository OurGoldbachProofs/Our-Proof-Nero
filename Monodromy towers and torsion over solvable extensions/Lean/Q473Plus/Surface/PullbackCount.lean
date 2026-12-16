import Q473Plus.Surface.LocalProfile
import Q473Plus.Surface.PullbackImage
import Q473Plus.Surface.DualContinuous

namespace Q473Plus.Surface
open Filter Topology
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {A : AbelianVariety K} (C : LayerCoordinates p (Fin 4) A.Points)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (ρ : Gal K →* G) (action : G.subtype.comp ρ = LayerCoordinates.representation (Gal K) C)

include action in
theorem pullback_dual_range (E : IntermediateField K (AlgebraicClosure K))
    (B : PullbackModel A (baseSpecMap E)) (F : (SurfaceEnd p)ˣ)
    (V : Subgroup G) (image : E.fixingSubgroup.map ρ = V) :
    (dualFrame (LayerCoordinates.representation (Gal ↥E)
      (transferred (B.geometricPoints (closureIso E)) C)).range F).range =
      V.map (dualFrame G F) := by
  apply dualFrame_range
  rw [pullback_image, ← image, ← action]
  ext g
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    exact ⟨ρ σ,⟨σ,hσ,rfl⟩,rfl⟩
  · rintro ⟨x,⟨σ,hσ,rfl⟩,rfl⟩
    exact ⟨σ,hσ,rfl⟩

include action in
set_option maxHeartbeats 1800000 in
theorem pullback_count [CompactSpace G] (bch : SurfaceBCH p) (D c a b v w e f q : ℤ_[p]) (L : ℕ)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1) (hc : c ∣ (p : ℤ_[p])^L)
    (F : (SurfaceEnd p)ˣ)
    (hF : ∀ X, F.val (rationalVector p X) = rationalVector p
      (symplecticBasis D ((p : ℤ_[p])^L) v w e f q (pow_ne_zero L (NeZero.ne _)) he hf hq X).val)
    (k : ℕ) (inside : ∀ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]), standardSimLie N →
      ∃ g : G, NormedSpace.exp (chartOperator F ((p : ℤ_[p])^k • N)) = (dualFrame G F g).val)
    (near : ∀ d : ℕ, k ≤ d → ∀ᶠ g in 𝓝 (1 : G), ∃ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]),
      standardSimLie N ∧ NormedSpace.exp (chartOperator F ((p : ℤ_[p])^d • N)) =
        (dualFrame G F g).val)
    (count : ℕ → ℕ → ℕ)
    (profile : ∀ᶠ j : ℕ in atTop, surfaceProfile D c a b v w L j
      (symplecticBasis D ((p : ℤ_[p])^L) v w e f q (pow_ne_zero L (NeZero.ne _)) he hf hq)
      (count j)) :
    ∀ᶠ j : ℕ in atTop, ∃ V : Subgroup G, IsOpen (V : Set G) ∧ (∀ x : V, ∃ y : V, y^2 = x) ∧
      ∀ (E : IntermediateField K (AlgebraicClosure K)) [NumberField ↥E]
        (B : PullbackModel A (baseSpecMap E)), E.fixingSubgroup.map ρ = V →
        ∀ h : ℕ, 0 < h → Nat.card (PrimaryTower B.variety p h) = p^(count j h) := by
  filter_upwards [local_profile bch D c a b v w e f q L he hf hq hc F hF (dualFrame G F) k
    ⟨dualFrame_injective G F, dualFrame_continuous G F, inside, near⟩ count profile] with j pr
  obtain ⟨V,op,sq,readout⟩ := pr
  refine ⟨V,op,sq,?_⟩
  intro E _ B image
  exact readout ↥E B.variety (transferred (B.geometricPoints (closureIso E)) C)
    (pullback_dual_range C G ρ action E B F V image)

end Q473Plus.Surface


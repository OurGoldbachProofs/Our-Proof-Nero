import Q473Plus.Surface.ActualPeriod
namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact Matrix Filter
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (C : ∀ (l : ℕ) [Fact l.Prime], LayerCoordinates l (Fin 4) A.Points)
  (polar : ∀ (l : ℕ) [Fact l.Prime],
    (LayerCoordinates.representation (Gal K) (C l)).range ≤ standardFour ℤ_[l])

theorem four_open (image : (fourRepresentation A C polar).range.index ≠ 0)
    (p : ℕ) [Fact p.Prime] :
    IsOpen {g : standardFour ℤ_[p] | g.val ∈ (LayerCoordinates.representation (Gal K) (C p)).range} := by
  classical
  let f := (evalFour p).toMonoidHom.comp (Pi.evalMonoidHom fourFactor p)
  let H := (fourRepresentation A C polar).range.map f
  have sur : Function.Surjective f := by
    intro g
    refine ⟨Function.update (1 : ∀ i, fourFactor i) p ((evalFour p).symm g),?_⟩
    change evalFour p (Function.update _ _ _ p) = _
    rw [Function.update_self,MulEquiv.apply_symm_apply]
  have fin : H.FiniteIndex := ⟨fun h => image (Nat.eq_zero_of_zero_dvd
    (h ▸ (fourRepresentation A C polar).range.index_map_dvd sur))⟩
  have cf : Continuous f :=
    (continuous_apply (⟨inferInstance⟩ : PLift (Fact p.Prime))).comp (continuous_apply p)
  have closed : IsClosed (H : Set (standardFour ℤ_[p])) :=
    ((isCompact_range (four_continuous A C polar)).image cf).isClosed
  have eq : (H : Set (standardFour ℤ_[p])) =
      {g : standardFour ℤ_[p] | g.val ∈ (LayerCoordinates.representation (Gal K) (C p)).range} := by
    ext g
    constructor
    · rintro ⟨_,⟨σ,rfl⟩,rfl⟩
      exact ⟨σ,rfl⟩
    · rintro ⟨σ,hσ⟩
      exact ⟨_,⟨σ,rfl⟩,Subtype.ext hσ⟩
  rw [← eq]
  exact H.isOpen_of_isClosed_of_finiteIndex closed

local instance five_prime_fact : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem fixed_five_period (image : (fourRepresentation A C polar).range.index ≠ 0)
    (analytic : GeometricUniformisation) (ref : FreeLieReferences 5)
    (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ r : ℕ in atTop, ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
      (∀ h : ℕ, 0 < h →
        Nat.card (PrimaryTower B.variety 5 h) = 5^(4*r*2^h-7*L+1+correction 5 L h)) ∧
      ∀ s, periodOfError 5 r s (fun h => Nat.card (PrimaryTower B.variety 5 h)) ↔
        4*5^(L-2) ∣ s := by
  have e := surface_actual_period (A := A) (C 5) (polar 5) (four_open A C polar image 5)
    analytic ref (by decide) L hL
  rw [show L-1=L-2+1 by omega,order_five_power] at e
  exact e
end Q473Plus.Surface

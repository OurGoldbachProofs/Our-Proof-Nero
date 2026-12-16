import Q484.Curve.StollDualRing
import Q484.Local.DualOpen

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Local
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {k : Type} [Field k] (X : Over (Spec (.of k))) [IsIntegral X.left]
local notation "F" => X.left.functionField

theorem stollDualGenericPair [Algebra k F] (D : Derivation k F F)
    (Z : Scheme.{0}) (π₁ π₂ : Z ⟶ X.left) (Δ : X.left ⟶ Z)
    (hpb : IsPullback π₁ π₂ X.hom X.hom) (d₁ : Δ ≫ π₁ = 𝟙 _) (d₂ : Δ ≫ π₂ = 𝟙 _)
    (q : Spec (.of (DualNumber F)) ⟶ Z)
    (h₁ : q ≫ π₁ = Spec.map (CommRingCat.ofHom (stollDualLift D)) ≫ X.left.fromSpecStalk (genericPoint X.left))
    (h₂ : q ≫ π₂ = Spec.map (CommRingCat.ofHom (stollDualLift (0 : Derivation k F F))) ≫
      X.left.fromSpecStalk (genericPoint X.left)) :
    dualZeroSection F ≫ q = X.left.fromSpecStalk (genericPoint X.left) ≫ Δ := by
  have proj (δ : Derivation k F F) :
      dualZeroSection F ≫ Spec.map (CommRingCat.ofHom (stollDualLift δ)) ≫
        X.left.fromSpecStalk (genericPoint X.left) = X.left.fromSpecStalk (genericPoint X.left) := by
    unfold dualZeroSection
    rw [← Spec.map_comp_assoc]
    change Spec.map (𝟙 X.left.functionField) ≫ _ = _
    rw [Spec.map_id,Category.id_comp]
  apply hpb.hom_ext
  · rw [Category.assoc,h₁,Category.assoc,d₁,Category.comp_id,proj]
  · rw [Category.assoc,h₂,Category.assoc,d₂,Category.comp_id,proj]

theorem stollDualGenericOpen (Z : Scheme.{0}) (Δ : X.left ⟶ Z)
    (q : Spec (.of (DualNumber F)) ⟶ Z)
    (hzero : dualZeroSection F ≫ q = X.left.fromSpecStalk (genericPoint X.left) ≫ Δ)
    (U : X.left.Opens) (hne : (U : Set X.left).Nonempty)
    (W : Z.Opens) (hΔ : U ≤ Δ ⁻¹ᵁ W) : ⊤ ≤ q ⁻¹ᵁ W := by
  obtain ⟨x,hx⟩ := hne
  have cx : closure ({genericPoint X.left} : Set X.left) = Set.univ :=
    (IrreducibleSpace.isIrreducible_univ X.left).closure_genericPoint isClosed_univ
  have gx : genericPoint X.left ⤳ x := specializes_iff_mem_closure.mpr (by rw [cx]; trivial)
  have hw : Δ (genericPoint X.left) ∈ W := hΔ (gx.mem_open U.isOpen hx)
  have h : Set.range (dualZeroSection F ≫ q) ⊆ W := by
    rw [hzero]
    rintro _ ⟨z,rfl⟩
    have hz : z = IsLocalRing.closedPoint (X.left.presheaf.stalk (genericPoint X.left)) :=
      Subsingleton.elim (α := PrimeSpectrum F) _ _
    have he : X.left.fromSpecStalk (genericPoint X.left) z = genericPoint X.left := by
      rw [hz]
      apply Scheme.fromSpecStalk_closedPoint
    exact (congrArg (fun z : X.left => Δ z ∈ W) he).mpr hw
  intro y _
  exact dual_open_range q W h (Set.mem_range_self y)

end
end Q484.Curve

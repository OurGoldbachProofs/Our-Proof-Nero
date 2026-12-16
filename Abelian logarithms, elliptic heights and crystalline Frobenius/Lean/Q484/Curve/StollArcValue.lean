import Q484.Geometry.ContinuousPull
import Q484.Geometry.AffineEval

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology Q484.Geometry
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1000000

private theorem arcValueRestrict {L : Type} [Field L] {Y : Scheme.{0}}
    (e : Spec (.of L) ⟶ Y) {U V : Y.Opens} (h : V ≤ U)
    (s : Γ(Y,U)) (hv : e (⊥ : PrimeSpectrum L) ∈ V) :
    sectionValue V (Y.presheaf.map (homOfLE h).op s) e hv =
      sectionValue U s e (h hv) := by
  have he : ⊤ ≤ e ⁻¹ᵁ V := by
    intro y _
    change e y ∈ V
    rw [show y = (⊥ : PrimeSpectrum L) from Subsingleton.elim (α := PrimeSpectrum L) _ _]
    exact hv
  exact congrArg (fun g : Γ(Y,U) ⟶ Γ(Spec (.of L), ⊤) =>
    (Scheme.ΓSpecIso (.of L)).hom (g s)) (e.map_appLE he (homOfLE h).op)

theorem stollArcValue {k L : Type} [Field k] [NontriviallyNormedField L] [Algebra k L]
    (X : Over (Spec (.of k))) [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (x : L → (Over.mk (fieldSpecMap k L) ⟶ X))
    (hx : ∀ w, (x w).left (⊥ : PrimeSpectrum L) ∈ U) (z : L)
    (hc : ∀ a, ContinuousAt (fun w => sectionValue U a (x w).left (hx w)) z)
    (hz : (x z).left (⊥ : PrimeSpectrum L) = genericPoint X.left)
    (V : X.left.Opens) [hV : Nonempty V] (s : Γ(X.left,V)) (t : Γ(X.left,U))
    (h : X.left.germToFunctionField V s = X.left.germToFunctionField U t) :
    ∀ᶠ w in 𝓝 z, ∃ hVw : (x w).left (⊥ : PrimeSpectrum L) ∈ V,
      sectionValue V s (x w).left hVw = sectionValue U t (x w).left (hx w) := by
  classical
  let ev : L → Γ(X.left,U) →+* L := fun w => (ambientEval U (x w) (hx w)).toRingHom
  have he (w : L) : Spec.map (CommRingCat.ofHom (ev w)) ≫ hU.fromSpec = (x w).left :=
    ambientEval_fromSpec U (x w) (hx w) hU
  have h0 : (Spec.map (CommRingCat.ofHom (ev z)) ≫ hU.fromSpec) (⊥ : PrimeSpectrum L) ∈ V := by
    rw [he z,hz]
    exact ((genericPoint_spec X.left).mem_open_set_iff V.isOpen).mpr (by simpa using hV)
  let g : L → L := fun w => if hw : (x w).left (⊥ : PrimeSpectrum L) ∈ V
    then sectionValue V s (x w).left hw else 0
  have hg : ∀ᶠ w in 𝓝 z, ∀ hw,
      g w = sectionValue V s (Spec.map (CommRingCat.ofHom (ev w)) ≫ hU.fromSpec) hw := by
    filter_upwards with w
    rw [he w]
    exact fun hw => dite_eq_left hw
  obtain ⟨_,hm⟩ := continuousPull hU.fromSpec V s ev z hc h0 g hg
  filter_upwards [hm] with w hw
  rw [he w] at hw
  refine ⟨hw,?_⟩
  have both : (x w).left (⊥ : PrimeSpectrum L) ∈ U ⊓ V := ⟨hx w,hw⟩
  letI : Nonempty (U ⊓ V : X.left.Opens) := ⟨⟨_,both⟩⟩
  have eq : X.left.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op s =
      X.left.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op t := by
    apply X.left.germToFunctionField_injective (U ⊓ V)
    unfold Scheme.germToFunctionField
    rw [X.left.presheaf.germ_res_apply,X.left.presheaf.germ_res_apply]
    exact h
  exact (arcValueRestrict (x w).left inf_le_right s both).symm.trans
    ((congrArg (fun a => sectionValue (U ⊓ V) a (x w).left both) eq).trans
      (arcValueRestrict (x w).left inf_le_left t both))

end Q484.Curve

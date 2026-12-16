import Q484.Curve.StollDualEval
import Q484.Curve.StollDualRing
import Q484.Geometry.Chart

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory TopologicalSpace Q484.Geometry
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] (X : Over (Spec (.of k))) [IsIntegral X.left]
local notation "F" => X.left.functionField
local notation "η" => genericPoint X.left
local notation "q₀" => X.left.fromSpecStalk η

theorem stollGenericDomain (U : X.left.Opens) [hU : Nonempty U] : ⊤ ≤ q₀ ⁻¹ᵁ U := by
  intro y _
  change q₀ y ∈ U
  have hy : y = IsLocalRing.closedPoint (X.left.presheaf.stalk η) :=
    Subsingleton.elim (α := PrimeSpectrum F) _ _
  rw [hy, Scheme.fromSpecStalk_closedPoint]
  exact ((genericPoint_spec X.left).mem_open_set_iff U.isOpen).mpr (by simpa using hU)

private theorem stalkApp {Y : Scheme.{0}} (x : Y) (U : Y.Opens) (hx : x ∈ U)
    (h : ⊤ ≤ (Y.fromSpecStalk x) ⁻¹ᵁ U) :
    (Y.fromSpecStalk x).appLE U ⊤ h ≫ (Scheme.ΓSpecIso (Y.presheaf.stalk x)).hom =
      Y.presheaf.germ U x hx := by
  unfold Scheme.Hom.appLE
  rw [Scheme.fromSpecStalk_app hx]
  simp only [Category.assoc, ← Functor.map_comp,
    Subsingleton.elim ((homOfLE (show (Y.fromSpecStalk x) ⁻¹ᵁ U ≤ ⊤ from le_top)).op ≫ (homOfLE h).op) (𝟙 _)]
  rw [(Spec (Y.presheaf.stalk x)).presheaf.map_id,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id]

theorem stollGenericValue (U : X.left.Opens) [hU : Nonempty U] (t : Γ(X.left,U)) :
    sectionValue (L := F) U t q₀ (stollGenericDomain X U (show (⊥ : PrimeSpectrum F) ∈
      (⊤ : (Spec F).Opens) from trivial)) = X.left.germToFunctionField U t :=
  ConcreteCategory.congr_hom (stalkApp η U
    (((genericPoint_spec X.left).mem_open_set_iff U.isOpen).mpr (by simpa using hU))
    (stollGenericDomain X U)) t

theorem stollDualGeneric [Algebra k X.left.functionField] (D : Derivation k F F)
    (U : X.left.Opens) [Nonempty U] :
    let q := Spec.map (CommRingCat.ofHom (stollDualLift D)) ≫ q₀
    ∃ h : ⊤ ≤ q ⁻¹ᵁ U, ∀ t : Γ(X.left,U),
      stollDualEval U q h t = stollDualLift D (X.left.germToFunctionField U t) := by
  let g := Spec.map (CommRingCat.ofHom (stollDualLift D))
  have h := stollGenericDomain X U
  have hh : ⊤ ≤ g ⁻¹ᵁ ⊤ := by simp
  refine ⟨fun y _ => h (show g y ∈ (⊤ : (Spec F).Opens) from trivial), ?_⟩
  intro t
  rw [← stollGenericValue X U t]
  have ht : g.appLE ⊤ ⊤ hh = g.appTop := Scheme.Hom.appLE_eq_app _ (U := ⊤)
  have hc := Scheme.Hom.appLE_comp_appLE g q₀ U ⊤ ⊤ h hh
  rw [ht] at hc
  exact (congrArg (fun u : Γ(X.left,U) ⟶ Γ(Spec (.of (DualNumber F)),⊤) =>
    (Scheme.ΓSpecIso (.of (DualNumber F))).hom (u t)) hc.symm).trans
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (stollDualLift D)))
        ((q₀).appLE U ⊤ h t))

end Q484.Curve



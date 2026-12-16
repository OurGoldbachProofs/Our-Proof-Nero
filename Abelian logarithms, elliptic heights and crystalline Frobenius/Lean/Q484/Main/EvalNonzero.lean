import Q484.Geometry.Chart

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Main
variable {L : Type} [Field L] {X : Scheme.{0}} (y : Spec (.of L) ⟶ X)

theorem eval_restrict {U V : X.Opens} (h : V ≤ U)
    (s : Γ(X, U)) (hv : y (⊥ : PrimeSpectrum L) ∈ V) :
    sectionValue V (X.presheaf.map (homOfLE h).op s) y hv =
      sectionValue U s y (h hv) := by
  have he : ⊤ ≤ y ⁻¹ᵁ V := by
    intro z _
    change y z ∈ V
    rw [show z = (⊥ : PrimeSpectrum L) from Subsingleton.elim (α := PrimeSpectrum L) _ _]
    exact hv
  exact congrArg (fun g : Γ(X, U) ⟶ Γ(Spec (.of L), ⊤) =>
    (Scheme.ΓSpecIso (.of L)).hom (g s)) (y.map_appLE he (homOfLE h).op)

theorem eval_nonzero {U : X.Opens} (s : Γ(X, U)) (hy : y (⊥ : PrimeSpectrum L) ∈ U) :
    sectionValue U s y hy ≠ 0 ↔ y (⊥ : PrimeSpectrum L) ∈ X.basicOpen s := by
  have he : ⊤ ≤ y ⁻¹ᵁ U := by
    intro z _
    change y z ∈ U
    rw [show z = (⊥ : PrimeSpectrum L) from Subsingleton.elim (α := PrimeSpectrum L) _ _]
    exact hy
  let a := y.appLE U ⊤ he s
  have h : (Spec (.of L)).basicOpen a = y ⁻¹ᵁ X.basicOpen s := by
    change (Spec (.of L)).basicOpen ((Spec (.of L)).presheaf.map (homOfLE he).op
      (y.app U s)) = _
    rw [Scheme.basicOpen_res, top_inf_eq, Scheme.preimage_basicOpen]
  change (Scheme.ΓSpecIso (.of L)).hom a ≠ 0 ↔
    (⊥ : PrimeSpectrum L) ∈ y ⁻¹ᵁ X.basicOpen s
  rw [← h]
  constructor
  · intro hn
    have hu := (isUnit_iff_ne_zero.mpr hn).map (Scheme.ΓSpecIso (.of L)).inv.hom
    have ha := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).hom_inv_id a
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at ha
    have hua : IsUnit a := ha ▸ hu
    rw [Scheme.basicOpen_of_isUnit _ hua]
    trivial
  · intro hm hz
    have ha := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).hom_inv_id a
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at ha
    have hzero : a = 0 := by rw [← ha, hz, map_zero]
    rw [hzero, Scheme.basicOpen_zero] at hm
    exact hm

end Q484.Main


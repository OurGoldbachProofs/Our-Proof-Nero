import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Q484.Local
noncomputable section

set_option backward.isDefEq.respectTransparency false in
theorem chartQuotientCompact {X : Scheme.{0}} (V : X.Opens)
    (hV : IsAffineOpen V) (a : Γ(X,V)) :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ X), CompactSpace Y ∧ q ⁻¹ᵁ V = ⊤ ∧
      RingHom.ker (q.app V).hom = Ideal.span {a} := by
  let J : Ideal Γ(X,V) := Ideal.span {a}
  let R := CommRingCat.of (Γ(X,V) ⧸ J)
  let π : Γ(X,V) ⟶ R := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let q := Spec.map π ≫ hV.fromSpec
  have hq : q ⁻¹ᵁ V = ⊤ := by
    apply top_unique
    intro y _
    change hV.fromSpec (Spec.map π y) ∈ (V : Set X)
    rw [← hV.range_fromSpec]
    exact Set.mem_range_self _
  refine ⟨Spec R, q, inferInstance, hq, ?_⟩
  have he : ⊤ ≤ q ⁻¹ᵁ V := hq.ge
  have hp : q.appLE V ⊤ he ≫ (Scheme.ΓSpecIso R).hom = π := by
    apply Spec.map_injective
    apply (cancel_mono hV.fromSpec).mp
    rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec q hV
      (isAffineOpen_top _) he, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
      ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  have hk (W : (Spec R).Opens) (hw : W ≤ q ⁻¹ᵁ V) (eq : W = q ⁻¹ᵁ V) :
      RingHom.ker (q.appLE V W hw).hom = RingHom.ker (q.app V).hom := by
    subst W
    rw [q.appLE_eq_app]
  rw [← hk ⊤ he hq.symm]
  ext b
  change q.appLE V ⊤ he b = 0 ↔ b ∈ J
  have hi := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1
  rw [← hi.eq_iff, map_zero]
  change (q.appLE V ⊤ he ≫ (Scheme.ΓSpecIso R).hom) b = 0 ↔ _
  rw [hp]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem chartQuotient {X : Scheme.{0}} [QuasiSeparatedSpace X] (V : X.Opens)
    (hV : IsAffineOpen V) (a : Γ(X,V)) :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ X), QuasiCompact q ∧ q ⁻¹ᵁ V = ⊤ ∧
      RingHom.ker (q.app V).hom = Ideal.span {a} := by
  obtain ⟨Y, q, hY, hq, hk⟩ := chartQuotientCompact V hV a
  exact ⟨Y, q, inferInstance, hq, hk⟩
end
end Q484.Local

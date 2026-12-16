import Q484.Readout.SectionDerivation

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Readout
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}
  {ρ : Type} [Fintype ρ] (C : RegularChart A e ρ)
  (x : Over.mk (fieldSpecMap K L) ⟶ A) (hx : x.left (⊥ : PrimeSpectrum L) ∈ C.U)

include hx in
private theorem sectionRing_domain : ⊤ ≤ x.left ⁻¹ᵁ C.U := by
  intro y _
  change x.left y ∈ C.U
  rw [Subsingleton.elim (α := PrimeSpectrum L) y ⊥]
  exact hx

def sectionRing (hx : x.left (⊥ : PrimeSpectrum L) ∈ C.U) : Γ(A.left,C.U) →+* L :=
  (x.left.appLE C.U ⊤ (sectionRing_domain C x hx) ≫ (Scheme.ΓSpecIso (.of L)).hom).hom

theorem sectionRing_apply (s : Γ(A.left,C.U)) :
    sectionRing C x hx s = sectionValue C.U s x.left hx := rfl

set_option backward.isDefEq.respectTransparency false in
theorem sectionRing_constants (a : K) :
    sectionRing C x hx (sectionConstants C a) = algebraMap K L a := by
  have hcomp : A.hom.appLE ⊤ C.U (by simp) ≫ x.left.appLE C.U ⊤ (sectionRing_domain C x hx) =
      (fieldSpecMap K L).appTop := by
    refine (Scheme.Hom.appLE_comp_appLE x.left A.hom ⊤ C.U ⊤ (by simp) (sectionRing_domain C x hx)).trans ?_
    have h : x.left ≫ A.hom = fieldSpecMap K L := Over.w x
    exact (Scheme.Hom.appLE_eq_app (x.left ≫ A.hom) (U := ⊤)).trans
      (congrArg (fun f : Spec (.of L) ⟶ Spec (.of K) => f.appTop) h)
  have h : ((Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appLE ⊤ C.U (by simp)) ≫
      (x.left.appLE C.U ⊤ (sectionRing_domain C x hx) ≫ (Scheme.ΓSpecIso (.of L)).hom) =
      CommRingCat.ofHom (algebraMap K L) := by
    erw [Category.assoc, ← Category.assoc (A.hom.appLE ⊤ C.U (by simp)), hcomp]
    unfold fieldSpecMap
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom h a

end
end Q484.Readout




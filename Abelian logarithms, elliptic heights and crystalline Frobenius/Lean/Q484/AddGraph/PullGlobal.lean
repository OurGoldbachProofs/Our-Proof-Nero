import Q484.Geometry.AffineEval
import Q484.Local.DualNaturality

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local

namespace Q484.AddGraph
noncomputable section

variable {K R S L : Type} [Field K] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] [Field L] [Algebra K L]

theorem pullGlobal (T : Over (Spec (.of K))) (m : T.left ⟶ Spec (.of R))
    (j : S →ₐ[K] R) (s : S) :
    (m ≫ Spec.map (CommRingCat.ofHom j.toRingHom)).appTop
      ((Scheme.ΓSpecIso (.of S)).inv s) =
      m.appTop ((Scheme.ΓSpecIso (.of R)).inv (j s)) := by
  rw [Scheme.Hom.comp_appTop]
  exact congrArg (fun v => m.appTop v) (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom j.toRingHom)).symm s)

theorem ambientEval_chartPull (φ : R →ₐ[K] L) (r : R) :
    ambientEval (A := Over.mk (chartBase K R)) (L := L) ⊤ (chartPull φ) (by trivial)
      ((Scheme.ΓSpecIso (.of R)).inv r) = φ r := by
  let f := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have h : (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ ⊤ (by simp) ≫
      (Scheme.ΓSpecIso (.of L)).hom = CommRingCat.ofHom φ.toRingHom := by
    rw [show f.appLE ⊤ ⊤ (by simp) = f.appTop from Scheme.Hom.appLE_eq_app f (U := ⊤)]
    unfold f
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom h r

end
end Q484.AddGraph

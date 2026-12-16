import Q484.JointCrystal.CurveFrameSection
import Q484.Mixed.SchemeTorus
import Q484.AddGraph.PullGlobal

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed Q484.AddGraph
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
private theorem sectionValue_inclusion {X : Scheme} {L : Type} [Field L] (V : X.Opens) (r : Γ(X,V))
    (t : Spec (.of L) ⟶ V.toScheme) (x : Spec (.of L) ⟶ X)
    (hx : t ≫ V.ι = x) (ht : x (⊥ : PrimeSpectrum L) ∈ V) :
    sectionValue V r x ht =
      (Scheme.ΓSpecIso (.of L)).hom (t.appTop (V.topIso.inv r)) := by
  subst x
  have hv : V.topIso.inv = V.ι.appLE V ⊤ V.ι_preimage_self.ge := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  have he := Scheme.Hom.appLE_comp_appLE t V.ι V ⊤ ⊤ V.ι_preimage_self.ge
    (by rw [Scheme.Hom.preimage_top])
  have ht' : t.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) = t.appTop :=
    Scheme.Hom.appLE_eq_app t (U := ⊤)
  rw [← hv, ht'] at he
  exact congrArg (fun a : Γ(X, V) ⟶ Γ(Spec (.of L), ⊤) =>
    (Scheme.ΓSpecIso (.of L)).hom (a r)) he.symm

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]

noncomputable def curveTorusReadout (V : G.left.Opens)
    (r : V.toScheme ⟶ (schemeTorus K Unit).left) : Γ(G.left,V) :=
  V.topIso.hom (r.appTop ((Scheme.ΓSpecIso (.of (torusRing K Unit))).inv
    (torusVariable (K := K) ((),true))))

theorem curve_torus_readout (V : G.left.Opens)
    (r : V.toScheme ⟶ (schemeTorus K Unit).left)
    (x : fieldRows G L) (t : Lˣ) (u : Spec (.of L) ⟶ V.toScheme)
    (hu : u ≫ V.ι = x.toMul.left)
    (hr : u ≫ r = (schemeTorusPoints K L Unit (fun _ => t)).left) :
    curveFrameSection V (curveTorusReadout (G := G) V r) x = (t : L) := by
  have h : x.toMul.left (⊥ : PrimeSpectrum L) ∈ V := by
    rw [← hu]
    exact (u (⊥ : PrimeSpectrum L)).property
  rw [curveFrameSection,dif_pos h,sectionValue_inclusion V _ u _ hu h,curveTorusReadout,
    Iso.hom_inv_id_apply,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
    ← Category.assoc,← Scheme.Hom.comp_appTop,hr,ConcreteCategory.comp_apply]
  let φ := torusPoint (K := K) (fun _ : Unit => t)
  have he := ambientEval_chartPull φ (torusVariable (K := K) ((),true))
  have heq : (Q484.Local.chartPull φ).left.appLE ⊤ ⊤ (by simp) =
      (Q484.Local.chartPull φ).left.appTop := Scheme.Hom.appLE_eq_app _ (U := ⊤)
  rw [ambientEval_apply,sectionValue,heq] at he
  unfold φ at he
  rw [torusPoint_var] at he
  exact he

end Q484.JointCrystal

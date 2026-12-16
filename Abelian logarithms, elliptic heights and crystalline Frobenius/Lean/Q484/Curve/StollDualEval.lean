import Q484.Local.DualOpen

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Local

noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1200000

def stollDualEval {Z : Scheme.{0}} (W : Z.Opens)
    (q : Spec (.of (DualNumber R)) ⟶ Z) (h : ⊤ ≤ q ⁻¹ᵁ W) : Γ(Z,W) →+* DualNumber R :=
  (q.appLE W ⊤ h ≫ (Scheme.ΓSpecIso (.of (DualNumber R))).hom).hom

theorem stollDualEval_pull {Z Y : Scheme.{0}} (diff : Z ⟶ Y)
    (V : Y.Opens) (W : Z.Opens) (hD : W ≤ diff ⁻¹ᵁ V)
    (q : Spec (.of (DualNumber R)) ⟶ Z) (h : ⊤ ≤ q ⁻¹ᵁ W)
    (h' : ⊤ ≤ (q ≫ diff) ⁻¹ᵁ V) (a : Γ(Y,V)) :
    stollDualEval W q h (diff.appLE V W hD a) = stollDualEval V (q ≫ diff) h' a :=
  congrArg (fun g : Γ(Y,V) ⟶ Γ(Spec (.of (DualNumber R)),⊤) =>
    (Scheme.ΓSpecIso (.of (DualNumber R))).hom (g a))
    (Scheme.Hom.appLE_comp_appLE q diff V W ⊤ hD h)

theorem stollDualEval_map {S : Type} [CommRing S] {Z : Scheme.{0}} (W : Z.Opens)
    (q : Spec (.of (DualNumber R)) ⟶ Z) (h : ⊤ ≤ q ⁻¹ᵁ W)
    (f : DualNumber R →+* DualNumber S)
    (h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom f) ≫ q) ⁻¹ᵁ W) (a : Γ(Z,W)) :
    f (stollDualEval W q h a) =
      stollDualEval W (Spec.map (CommRingCat.ofHom f) ≫ q) h' a := by
  let g := Spec.map (CommRingCat.ofHom f)
  have hh : ⊤ ≤ g ⁻¹ᵁ ⊤ := by simp
  have ht : g.appLE ⊤ ⊤ hh = g.appTop := Scheme.Hom.appLE_eq_app _ (U := ⊤)
  have hf (b : Γ(Spec (.of (DualNumber R)),⊤)) :
      f ((Scheme.ΓSpecIso (.of (DualNumber R))).hom b) =
        (Scheme.ΓSpecIso (.of (DualNumber S))).hom (g.appTop b) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)).symm b
  refine (hf (q.appLE W ⊤ h a)).trans ?_
  have hc := Scheme.Hom.appLE_comp_appLE g q W ⊤ ⊤ h hh
  rw [ht] at hc
  exact congrArg (fun u : Γ(Z,W) ⟶ Γ(Spec (.of (DualNumber S)),⊤) =>
    (Scheme.ΓSpecIso (.of (DualNumber S))).hom (u a)) hc

end
end Q484.Curve


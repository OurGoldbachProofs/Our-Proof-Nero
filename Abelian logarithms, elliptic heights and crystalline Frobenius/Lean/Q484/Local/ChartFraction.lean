import Q484.Geometry.Chart

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Local
noncomputable section
universe u
variable {R K : Type u} [CommRing R] [Field K]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

def affineConst (V : (Spec (.of R)).Opens) (a : R) : Γ(Spec (.of R), V) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫
    Scheme.Hom.appLE (𝟙 (Spec (.of R))) ⊤ V (by simp)) a

theorem chart_fraction (U : (Spec (.of R)).Opens) (s : Γ(Spec (.of R), U))
    (x : PrimeSpectrum R) (hx : x ∈ U) :
    ∃ a b : R, b ∉ x.asIdeal ∧ ∃ h : PrimeSpectrum.basicOpen b ≤ U,
      Scheme.Hom.appLE (𝟙 (Spec (.of R))) U (PrimeSpectrum.basicOpen b)
        h s * affineConst (PrimeSpectrum.basicOpen b) b =
      affineConst (PrimeSpectrum.basicOpen b) a := by
  obtain ⟨b, hb, h, a, ha⟩ := StructureSheaf.exists_const (R := R) (M := R) U s x hx
  refine ⟨a, b, hb, h, ?_⟩
  change (structureSheafInType R R).obj.map h.hom.op s *
    StructureSheaf.const b 1 (PrimeSpectrum.basicOpen b) (by simp) =
    StructureSheaf.const a 1 (PrimeSpectrum.basicOpen b) (by simp)
  rw [← ha]
  exact StructureSheaf.const_mul_cancel _ _ _ _ _ _

theorem chart_fraction_value (U : (Spec (.of R)).Opens) (s : Γ(Spec (.of R), U))
    (x : PrimeSpectrum R) (hx : x ∈ U) :
    ∃ a b : R, b ∉ x.asIdeal ∧ ∀ (φ : R →+* K), φ b ≠ 0 →
      ∃ hy, sectionValue U s (Spec.map (CommRingCat.ofHom φ)) hy = φ a / φ b := by
  obtain ⟨a,b,hb,h,hs⟩ := chart_fraction U s x hx
  refine ⟨a,b,hb,?_⟩
  intro φ hφ
  let f := Spec.map (CommRingCat.ofHom φ)
  let V : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen b
  have hy : f (⊥ : PrimeSpectrum K) ∈ V := hφ
  have ht : ⊤ ≤ f ⁻¹ᵁ V := by
    intro y _
    change f y ∈ V
    rw [show y = (⊥ : PrimeSpectrum K) from Subsingleton.elim _ _]
    exact hy
  have hu : ⊤ ≤ f ⁻¹ᵁ U := fun _ h' => h (ht h')
  let ev := f.appLE V ⊤ ht ≫ (Scheme.ΓSpecIso (.of K)).hom
  have top : (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ ⊤ (by simp) ≫
      (Scheme.ΓSpecIso (.of K)).hom = CommRingCat.ofHom φ := by
    rw [show f.appLE ⊤ ⊤ (by simp) = f.appTop from Scheme.Hom.appLE_eq_app f (U := ⊤)]
    change (Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec.map (CommRingCat.ofHom φ)).appTop ≫ (Scheme.ΓSpecIso (.of K)).hom = _
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have pull (W : (Spec (.of R)).Opens) (hw : V ≤ W) (hw' : ⊤ ≤ f ⁻¹ᵁ W) :
      Scheme.Hom.appLE (𝟙 (Spec (.of R))) W V hw ≫ f.appLE V ⊤ ht =
      f.appLE W ⊤ hw' := by
    refine (Scheme.Hom.appLE_comp_appLE f (𝟙 _) W V ⊤ hw ht).trans ?_
    have transport (g : Spec (.of K) ⟶ Spec (.of R)) (hg : g = f)
        (hgw : ⊤ ≤ g ⁻¹ᵁ W) : g.appLE W ⊤ hgw = f.appLE W ⊤ hw' := by
      subst g
      rfl
    exact transport (f ≫ 𝟙 _) (Category.comp_id f) hw'
  have evc (r : R) : ev (affineConst V r) = φ r := by
    have he : (Scheme.ΓSpecIso (.of R)).inv ≫
        Scheme.Hom.appLE (𝟙 (Spec (.of R))) ⊤ V (by simp) ≫ ev = CommRingCat.ofHom φ := by
      unfold ev
      rw [← Category.assoc _ (f.appLE V ⊤ ht), pull ⊤ le_top (by simp)]
      exact top
    exact congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of K => g r) he
  have evs : ev (Scheme.Hom.appLE (𝟙 (Spec (.of R))) U V h s) =
      sectionValue U s f (h hy) :=
    congrArg (fun g : Γ(Spec (.of R), U) ⟶ Γ(Spec (.of K), ⊤) =>
      (Scheme.ΓSpecIso (.of K)).hom (g s)) (pull U h hu)
  refine ⟨h hy, (eq_div_iff hφ).mpr ?_⟩
  have he := congrArg (fun r => ev r) hs
  change ev (Scheme.Hom.appLE (𝟙 (Spec (.of R))) U V h s * affineConst V b) = ev (affineConst V a) at he
  rw [map_mul, evs, evc, evc] at he
  exact he

end
end Q484.Local






import Q484.Geometry.UltraEval
import Q484.Local.ChartFraction

open CategoryTheory AlgebraicGeometry Filter Q484.Local

namespace Q484.Geometry
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

/-- The evaluation argument of Local.chart_fraction_value with the basic open
and fraction fixed before choosing the target field. -/
theorem fixed_fraction_value {R K : Type} [CommRing R] [Field K]
    (U : (Spec (.of R)).Opens) (s : Γ(Spec (.of R), U))
    (a b : R) (h : PrimeSpectrum.basicOpen b ≤ U)
    (hs : Scheme.Hom.appLE (𝟙 (Spec (.of R))) U (PrimeSpectrum.basicOpen b)
        h s * affineConst (PrimeSpectrum.basicOpen b) b =
      affineConst (PrimeSpectrum.basicOpen b) a)
    (φ : R →+* K) (hφ : φ b ≠ 0) :
    ∃ hy, sectionValue U s (Spec.map (CommRingCat.ofHom φ)) hy = φ a / φ b := by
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

/-- A section at the ultraproduct point is represented by its evaluations
on a large set, using the same denominator over both fields. -/
theorem ultraTransfer {I K L R : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] (u : Ultrafilter I) (ev : I → R →ₐ[K] L)
    {X : Scheme.{0}} (f : Spec (.of R) ⟶ X) (U : X.Opens) (s : Γ(X, U))
    (h : (Spec.map (CommRingCat.ofHom (ultraEval u ev)) ≫ f)
      (⊥ : PrimeSpectrum (UltraField u L)) ∈ U) :
    ∃ g : I → L, (↑g : UltraField u L) =
      sectionValue U s (Spec.map (CommRingCat.ofHom (ultraEval u ev)) ≫ f) h ∧
      ∀ᶠ i in (u : Filter I), ∃ hi, g i = sectionValue U s
        (Spec.map (CommRingCat.ofHom (ev i).toRingHom) ≫ f) hi := by
  obtain ⟨a,b,hb,hle,hs⟩ := chart_fraction (f ⁻¹ᵁ U) (f.app U s)
    (PrimeSpectrum.comap (ultraEval u ev) (⊥ : PrimeSpectrum (UltraField u L))) h
  have hn : ultraEval u ev b ≠ 0 := hb
  have he : ∀ᶠ i in (u : Filter I), ev i b ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro hz
    apply hn
    change (↑(fun i => ev i b) : UltraField u L) = ↑(fun _ : I => (0 : L))
    exact Germ.coe_eq.mpr hz
  refine ⟨fun i => ev i a / ev i b, ?_, ?_⟩
  · obtain ⟨_, hv⟩ := fixed_fraction_value _ _ a b hle hs (ultraEval u ev) hn
    exact hv.symm
  · filter_upwards [he] with i hi
    obtain ⟨hy, hv⟩ := fixed_fraction_value _ _ a b hle hs (ev i).toRingHom hi
    exact ⟨hy, hv.symm⟩

end
end Q484.Geometry

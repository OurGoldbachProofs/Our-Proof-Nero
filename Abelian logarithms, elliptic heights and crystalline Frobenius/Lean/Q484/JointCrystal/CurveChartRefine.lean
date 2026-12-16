import Q484.Local.DualNaturality
open CategoryTheory AlgebraicGeometry
namespace Q484.JointCrystal
open Q484.Local

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B] (f : B)

def curveChartRefine :
    Over.mk (chartBase K (Localization.Away f)) ⟶ Over.mk (chartBase K B) :=
  chartPull (IsScalarTower.toAlgHom K B (Localization.Away f))

theorem curveChartRefine_range :
    Set.range (curveChartRefine K f).left =
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum B)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away f) f

variable {K} {F : Type} [Field F] [Algebra K F] (φ : B →ₐ[K] F)

theorem curveChartRefine_comp (ψ : Localization.Away f →ₐ[K] F)
    (hψ : ∀ a, ψ (algebraMap B (Localization.Away f) a) = φ a) :
    chartPull ψ ≫ curveChartRefine K f = chartPull φ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away f))) =
    Spec.map (CommRingCat.ofHom φ.toRingHom)
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  exact hψ a

theorem curveChartRefine_lift (hf : φ f ≠ 0) :
    ∃! ψ : Localization.Away f →ₐ[K] F,
      (∀ a, ψ (algebraMap B (Localization.Away f) a) = φ a) ∧
        chartPull ψ ≫ curveChartRefine K f = chartPull φ := by
  have hu : ∀ m : Submonoid.powers f, IsUnit (φ.toRingHom m) := by
    rintro ⟨m,hm⟩
    obtain ⟨n,rfl⟩ := hm
    change IsUnit (φ (f ^ n))
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hf).pow n
  let l : Localization.Away f →+* F := IsLocalization.lift hu
  have hl (a : B) : l (algebraMap B (Localization.Away f) a) = φ a :=
    IsLocalization.lift_eq hu a
  let ψ : Localization.Away f →ₐ[K] F :=
    { l with
      commutes' := by
        intro a
        change l (algebraMap K (Localization.Away f) a) = _
        rw [IsScalarTower.algebraMap_apply K B (Localization.Away f),hl,φ.commutes] }
  refine ⟨ψ,⟨hl,curveChartRefine_comp f φ ψ hl⟩,?_⟩
  intro χ hχ
  have he : χ.toRingHom = l := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    apply RingHom.ext
    intro a
    exact (hχ.1 a).trans (hl a).symm
  exact AlgHom.ext fun z => DFunLike.congr_fun he z

end
end Q484.JointCrystal

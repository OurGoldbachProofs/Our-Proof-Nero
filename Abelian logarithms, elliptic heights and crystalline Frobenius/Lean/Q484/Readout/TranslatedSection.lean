import Q484.Readout.TranslatedChart
import Q484.Geometry.Translations
import Q484.Geometry.PullChart
import Q484.Local.AmbientValue

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology

namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A}

set_option maxHeartbeats 2400000

private theorem sectionTranslatedPoint (x y : fieldRows E.total ℂ) :
    ambientBasePoint y.toMul ≫ pointTranslation (ambientAddEquiv E.total ℂ x) =
      ambientBasePoint (x + y).toMul := by
  exact (pointTranslation_apply (ambientAddEquiv E.total ℂ x)
    (ambientAddEquiv E.total ℂ y)).trans
    (congrArg Additive.toMul (map_add (ambientAddEquiv E.total ℂ) x y).symm)

variable {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (x : fieldRows E.total ℂ) (hx : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U)
    (s : Γ(E.total.left, C.U))

private theorem translatedOrigin :
    baseOrigin ℂ E.origin ≫ pointTranslation (ambientAddEquiv E.total ℂ x) =
      ambientBasePoint x.toMul := by
  have he := sectionTranslatedPoint (E := E) x 0
  rw [add_zero] at he
  have hz : baseOrigin ℂ E.origin = ambientBasePoint (0 : fieldRows E.total ℂ).toMul := by
    rw [Q484.Local.baseOrigin_one]
    exact (congrArg Additive.toMul (map_zero (ambientAddEquiv E.total ℂ))).symm
  rw [hz]
  exact he

noncomputable def translatedSectionChart
    (hx : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) (s : Γ(E.total.left, C.U)) :
    RegularChart (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) Unit :=
  let D : RegularChart E.total base Unit := ⟨C.U, C.he, fun _ => s⟩
  let T := pointTranslation (ambientAddEquiv E.total ℂ x)
  { U := T.left ⁻¹ᵁ (baseChart ℂ D).U
    he := by
      change pointSupport _ (baseOrigin ℂ E.origin ≫ T) ∈ (baseChart ℂ D).U
      rw [translatedOrigin (E := E) x]
      exact (baseChart_mem ℂ D _).mpr hx
    coord := fun _ => T.left.app (baseChart ℂ D).U ((baseChart ℂ D).coord ()) }

variable {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (h : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))

include h in
theorem translatedSection :
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧
      (∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
        ∃ hz : (x + exp (t.symm z)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
          f z = sectionValue C.U s (x + exp (t.symm z)).toMul.left hz) ∧
      ∀ v, fderiv ℂ f 0 v = Lie.eval _ _ (t.symm v)
        ((translatedSectionChart C x hx s).germ ()) := by
  let D : RegularChart E.total base Unit := ⟨C.U, C.he, fun _ => s⟩
  let T := pointTranslation (ambientAddEquiv E.total ℂ x)
  let B := translatedSectionChart C x hx s
  obtain ⟨f, hf, he, hd⟩ := h t B.U B.he (B.coord ())
  refine ⟨f, hf, ?_, hd⟩
  filter_upwards [he] with z hz
  obtain ⟨hmz, hv⟩ := hz
  have hh : ∃ hmem : pointSupport _ (ambientBasePoint (exp (t.symm z)).toMul ≫ T) ∈
      (baseChart ℂ D).U, f z = (baseChart ℂ D).evalK
        (ambientBasePoint (exp (t.symm z)).toMul ≫ T) hmem () := ⟨hmz, hv⟩
  unfold T at hh
  rw [sectionTranslatedPoint (E := E)] at hh
  obtain ⟨hmem, heq⟩ := hh
  have hy := (baseChart_mem ℂ D _).mp hmem
  exact ⟨hy, heq.trans (baseChart_eval ℂ D _ hy hmem ())⟩

include h t in
theorem translatedSection_line (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) :
    ∃ f : ℂ → ℂ,
      (∀ᶠ a in 𝓝 (0 : ℂ),
        ∃ ha : (x + exp (a • z)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
          f a = sectionValue C.U s (x + exp (a • z)).toMul.left ha) ∧
      HasDerivAt f (Lie.eval _ _ z ((translatedSectionChart C x hx s).germ ())) 0 := by
  obtain ⟨f, hf, he, hd⟩ := translatedSection C x hx s h t
  have hl : HasDerivAt (fun a : ℂ => a • t z) (t z) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).smul_const (t z)
  refine ⟨fun a => f (a • t z), ?_, ?_⟩
  · have ht : Tendsto (fun a : ℂ => a • t z) (𝓝 0) (𝓝 0) := by
      simpa using hl.continuousAt.tendsto
    filter_upwards [ht.eventually he] with a ha
    simpa only [map_smul, LinearEquiv.symm_apply_apply] using ha
  · have hd' := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    rw [hd, LinearEquiv.symm_apply_apply] at hd'
    exact hd'

end Q484.Readout

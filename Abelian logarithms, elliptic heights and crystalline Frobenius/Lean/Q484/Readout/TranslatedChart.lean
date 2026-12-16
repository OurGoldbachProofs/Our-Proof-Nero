import Q484.Arch.ComplexExponential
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

private theorem translatedPoint (x y : fieldRows E.total ℂ) :
    ambientBasePoint y.toMul ≫ pointTranslation (ambientAddEquiv E.total ℂ x) =
      ambientBasePoint (x + y).toMul := by
  exact (pointTranslation_apply (ambientAddEquiv E.total ℂ x)
    (ambientAddEquiv E.total ℂ y)).trans
    (congrArg Additive.toMul (map_add (ambientAddEquiv E.total ℂ) x y).symm)

theorem translatedChart
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (h : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ)) {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (x : fieldRows E.total ℂ) (hx : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U)
    (i : ρ) :
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧
      ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
        ∃ hz : (x + exp (t.symm z)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
          f z = C.eval (x + exp (t.symm z)).toMul hz i := by
  let T := pointTranslation (ambientAddEquiv E.total ℂ x)
  have h0 : baseOrigin ℂ E.origin ≫ T = ambientBasePoint x.toMul := by
    have he := translatedPoint (E := E) x 0
    rw [add_zero] at he
    have hz : baseOrigin ℂ E.origin = ambientBasePoint (0 : fieldRows E.total ℂ).toMul := by
      rw [Q484.Local.baseOrigin_one]
      exact (congrArg Additive.toMul (map_zero (ambientAddEquiv E.total ℂ))).symm
    rw [hz]
    exact he
  have hm : pointSupport _ (baseOrigin ℂ E.origin) ∈ T.left ⁻¹ᵁ (baseChart ℂ C).U := by
    change pointSupport _ (baseOrigin ℂ E.origin ≫ T) ∈ (baseChart ℂ C).U
    rw [h0]
    exact (baseChart_mem ℂ C _).mpr hx
  obtain ⟨f, hf, he, _⟩ := h t _ hm (T.left.app (baseChart ℂ C).U ((baseChart ℂ C).coord i))
  refine ⟨f, hf, ?_⟩
  filter_upwards [he] with z hz
  obtain ⟨hmz, hv⟩ := hz
  have hh : ∃ hmem : pointSupport _ (ambientBasePoint (exp (t.symm z)).toMul ≫ T) ∈
      (baseChart ℂ C).U, f z = (baseChart ℂ C).evalK
        (ambientBasePoint (exp (t.symm z)).toMul ≫ T) hmem i := ⟨hmz, hv⟩
  unfold T at hh
  rw [translatedPoint (E := E)] at hh
  obtain ⟨hmem, heq⟩ := hh
  have hy := (baseChart_mem ℂ C _).mp hmem
  exact ⟨hy, heq.trans (baseChart_eval ℂ C _ hy hmem i)⟩

end Q484.Readout

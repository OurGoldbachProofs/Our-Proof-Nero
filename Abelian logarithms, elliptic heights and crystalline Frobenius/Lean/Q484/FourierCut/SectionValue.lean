import Q484.FourierCut.JetValue
import Q484.Readout.SectionRadius
import Q484.Readout.AlgebraicJet
import Q484.Readout.SectionFlow
import Q484.Readout.ChartOrbit
import Q484.Readout.GridTube

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.FourierCut
open Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total E.origin ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (h : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D i s) y.toMul.left hy)

set_option maxHeartbeats 2600000

include h hD in
theorem holoMultiDeriv_sectionJet (σ : L →ₐ[K] ℂ) (x : fieldRows E.total L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (s : Γ(E.total.left, C.U))
    (v : Fin n → Fin n → ℂ) (p : Fin n → ℂ)
    {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f p)
    (he : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), f (p + ∑ j, z j • v j) =
      sectionAt C s (restrictPoints E.total (embeddingArrow σ) x + exp (t.symm z)))
    (m : Fin n → ℕ) :
    holoMultiDeriv v m f p / (∏ j, ((m j).factorial : ℂ)) = σ (sectionJet C D x hx s m) := by
  obtain ⟨r, hr, hs⟩ := sectionJet_hasSum C h t D hD σ x hx s
  refine (div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))).mpr ?_
  · exact_mod_cast (Nat.factorial_pos (m j)).ne'
  apply holoMultiDeriv_eq_coeff (fun k => σ (sectionJet C D x hx s k)) v p hf
  filter_upwards [he, Metric.ball_mem_nhds (0 : Fin n → ℂ) hr] with z hz hz'
  rw [hz]
  exact hs z (by simpa using hz')

include h hD in
theorem holoMultiDeriv_sectionJet_radius (σ : L →ₐ[K] ℂ) (x : fieldRows E.total L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (s : Γ(E.total.left, C.U))
    (v : Fin n → Fin n → ℂ) (p : Fin n → ℂ)
    {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f p)
    (he : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), f (p + ∑ j, z j • v j) =
      sectionAt C s (restrictPoints E.total (embeddingArrow σ) x + exp (t.symm z)))
    {R W : ℝ} (hm : ∀ z : Fin n → ℂ, ‖z‖ < R →
      (restrictPoints E.total (embeddingArrow σ) x + exp (t.symm z)).toMul.left
        (⊥ : PrimeSpectrum ℂ) ∈ C.U)
    (hb : ∀ z : Fin n → ℂ, ‖z‖ < R → ‖sectionAt C s
      (restrictPoints E.total (embeddingArrow σ) x + exp (t.symm z))‖ ≤ W)
    (z : Fin n → ℂ) (hz : ‖z‖ < R) :
    HasSum (fun m => holoMultiDeriv v m f p / (∏ j, ((m j).factorial : ℂ)) *
      ∏ i, z i ^ m i)
      (sectionAt C s (restrictPoints E.total (embeddingArrow σ) x + exp (t.symm z))) := by
  refine (sectionJet_radius C h t D hD σ x hx s hm hb z hz).congr_fun ?_
  intro m
  rw [holoMultiDeriv_sectionJet C h t D hD σ x hx s v p hf he m]

end
end Q484.FourierCut

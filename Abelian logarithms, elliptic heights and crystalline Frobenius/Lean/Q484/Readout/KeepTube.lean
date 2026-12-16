import Q484.Readout.SectionTubeOpen
import Q484.Readout.ChartKeep

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase

set_option maxHeartbeats 2200000 in
theorem keepTube {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (c : E.parameters (Fin n)) (good : chartGood c)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (x : FullGrid (Fin n) N) (hx : chartKeep C Q label x) (σ : L →ₐ[K] ℂ)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) :
    ∃ R : ℝ, 0 < R ∧ ∀ j i (v : Fin n → ℂ), ‖v‖ < R →
      sectionTube C c good σ.toRingHom (gridBlock Q label x j) (C.coord i) v
        (sectionAt C (C.coord i) (restrictPoints E.total (embeddingArrow σ) (gridBlock Q label x j)
          + exp ((baseCoordinates ℂ c good).symm v))) := by
  let y := fun j => restrictPoints E.total (embeddingArrow σ) (gridBlock Q label x j)
  let t := baseCoordinates ℂ c good
  have hm : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ∀ j,
      (y j + exp (t.symm w)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U := by
    apply eventually_all.mpr
    intro j
    obtain ⟨f,_,he,_⟩ := translatedSection C (y j) (chartOrbit_mem C σ _ (hx j)) 0 hexp t
    exact he.mono fun w hw => hw.choose
  obtain ⟨R,hR,hr⟩ := Metric.eventually_nhds_iff.mp hm
  refine ⟨R,hR,?_⟩
  intro j i v hv
  refine sectionTube_open C c good σ.toRingHom σ.commutes exp hexp _ _ v hv ?_
  intro w hw
  exact hr (y := w) (by simpa using hw) j

end Q484.Readout

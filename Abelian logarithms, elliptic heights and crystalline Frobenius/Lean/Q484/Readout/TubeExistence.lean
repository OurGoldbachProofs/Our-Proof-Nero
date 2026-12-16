import Q484.Readout.SectionProduct

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Spread

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}

set_option maxHeartbeats 1800000

theorem sectionTube_exists {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (c : E.parameters (Fin n)) (good : chartGood c) (ψ : L →+* ℂ)
    (x : fieldRows E.total L) (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (s : Γ(E.total.left,C.U)) :
    letI : Algebra K ℂ := (ψ.comp (algebraMap K L)).toAlgebra
    ∀ exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ,
      complexExponential E exp → ∃ R W : ℝ, 0 < R ∧ 0 < W ∧
        ∀ v : Fin n → ℂ, ‖v‖ < R → ∃ z, sectionTube C c good ψ x s v z ∧ ‖z‖ ≤ W := by
  letI : Algebra K ℂ := (ψ.comp (algebraMap K L)).toAlgebra

  intro exp h
  let σ : L →ₐ[K] ℂ := { ψ with commutes' := fun _ => rfl }
  let y := restrictPoints E.total (embeddingArrow σ) x
  let t := baseCoordinates ℂ c good
  obtain ⟨f,ha,he,_⟩ := translatedSection C y (chartOrbit_mem C σ x hx) s h t
  have hb : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ‖f w‖ < ‖f 0‖ + 1 :=
    ha.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hh : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      (y + exp (t.symm w)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U ∧
      ‖sectionAt C s (y + exp (t.symm w))‖ ≤ ‖f 0‖ + 1 := by
    filter_upwards [he,hb] with w hw hw'
    obtain ⟨hm,hv⟩ := hw
    exact ⟨hm, by simpa only [sectionAt, dif_pos hm, hv] using hw'.le⟩
  obtain ⟨R,hR,hr⟩ := Metric.eventually_nhds_iff.mp hh
  have hball (w : Fin n → ℂ) (hw : ‖w‖ < R) := hr (y := w) (by simpa using hw)
  refine ⟨R, ‖f 0‖ + 1, hR, by positivity, ?_⟩
  intro v hv
  exact ⟨sectionAt C s (y + exp (t.symm v)), ⟨exp,h,R,‖f 0‖ + 1,hv,
    fun w hw => (hball w hw).1, fun w hw => (hball w hw).2, rfl⟩, (hball v hv).2⟩

end Q484.Readout



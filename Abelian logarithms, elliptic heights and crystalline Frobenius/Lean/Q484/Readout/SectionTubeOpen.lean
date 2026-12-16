import Q484.Readout.SectionProduct

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase

set_option maxHeartbeats 2400000 in
theorem sectionTube_open {K L : Type} [Field K] [Field L] [Algebra K L]
    [inst : Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
    {ρ : Type} [Fintype ρ] {n : ℕ} {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (c : E.parameters (Fin n)) (good : chartGood c)
    (ψ : L →+* ℂ) (hψ : ∀ k : K, ψ (algebraMap K L k) = algebraMap K ℂ k)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (x : fieldRows E.total L) (s : Γ(E.total.left,C.U))
    {R : ℝ} (v : Fin n → ℂ) (hv : ‖v‖ < R) :
    let σ : L →ₐ[K] ℂ := { ψ with commutes' := hψ }
    let y := restrictPoints E.total (embeddingArrow σ) x
    let t := baseCoordinates ℂ c good
    (∀ w : Fin n → ℂ, ‖w‖ < R →
      (y + exp (t.symm w)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) →
    sectionTube C c good ψ x s v (sectionAt C s (y + exp (t.symm v))) := by
  have he : inst = (ψ.comp (algebraMap K L)).toAlgebra :=
    by
      apply Algebra.algebra_ext
      intro k
      exact (hψ k).symm
  subst inst
  letI : Algebra K ℂ := (ψ.comp (algebraMap K L)).toAlgebra
  intro σ y t hm
  let r := (‖v‖ + R) / 2
  have hvr : ‖v‖ < r := by unfold r; linarith
  have hr : r < R := by unfold r; linarith
  have hsub : Metric.closedBall (0 : Fin n → ℂ) r ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hr
  have hc := (sectionAt_differentiable C hexp t y s hm).continuousOn.mono hsub
  obtain ⟨W,hW⟩ := (isCompact_closedBall (0 : Fin n → ℂ) r).exists_bound_of_continuousOn hc
  exact ⟨exp,hexp,r,W,hvr,fun w hw => hm w (hw.trans hr),
    fun w hw => hW w (by simpa using hw.le),rfl⟩

end Q484.Readout


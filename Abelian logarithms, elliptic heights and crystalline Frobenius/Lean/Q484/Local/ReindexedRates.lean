import Q484.Local.SampledRates

namespace Q484.Local
open NumberField Q484.Division Q484.Smooth Q484.Criterion Q484.PositiveSection

variable {K F I S X : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] {p : ℕ} [Fact p.Prime] {place : Ideal (𝓞 K)} [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] {W : ℝ}

theorem reindexedRates (A : S → Matrix X X F) (e : I → X)
    (h : letterRates p place W A) :
    letterRates p place W (fun s => (A s).submatrix e e) := by
  obtain ⟨hz,ha,J,hJ,hn,hc⟩ := h
  exact ⟨fun v s i j => hz v s (e i) (e j), fun τ s i j => ha τ s (e i) (e j),
    J,hJ,hn,fun s i j => hc s (e i) (e j)⟩

theorem reindexedCorrectedRates [Fintype X] [Fintype I] (A : S → Matrix X X F)
    (U : Matrix X X F) (e : I ≃ X)
    (h : letterRates p place W (fun s => A s * U)) :
    letterRates p place W (fun s => (A s).submatrix e e * U.submatrix e e) := by
  simpa only [Matrix.submatrix_mul_equiv] using
    (reindexedRates (fun s => A s * U) e h)

end Q484.Local

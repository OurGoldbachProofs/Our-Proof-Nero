import Q484.Signed.SigmaBernardiMorphismLog
import Q484.Height.BernardiLocalPair

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.Mixed Filter Topology PowerSeries
open scoped Classical
noncomputable section

local instance bernardiDataPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

structure SigmaBernardiTopology (W : WeierstrassCurve.Affine ℤ)
    [∀ q, TopologicalSpace (bernardiFibre W q)] where
  fg : AddGroup.FG (W.map (Int.castRingHom ℚ)).Point
  top : ∀ q, IsTopologicalAddGroup (bernardiFibre W q)
  compact : ∀ q, CompactSpace (bernardiFibre W q)
  sep : ∀ q, T2Space (bernardiFibre W q)
  disconnected : ∀ q, TotallyDisconnectedSpace (bernardiFibre W q)
  lift : ∀ q : Nat.Primes, ∃ x y z : bernardiFibre W q → ℚ_[q.val],
      ContinuousAt x 0 ∧ ContinuousAt y 0 ∧ ContinuousAt z 0 ∧
      x 0 = 0 ∧ y 0 ≠ 0 ∧ z 0 = 0 ∧
      ∀ᶠ A in 𝓝 0, A ≠ 0 → z A ≠ 0 ∧
        x A = bernardiActualX W q.val A * z A ∧ y A = bernardiActualY W q.val A * z A

structure SigmaBernardiPadic (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [∀ q, TopologicalSpace (bernardiFibre W q)] where
  e : ℚ_[p.val] → bernardiFibre W p
  he : Filter.map e (𝓝 0) = 𝓝 0
  haddExp : ∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2
  a : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val]))
  ht : ∀ᶠ z in 𝓝 0, a.t z = bernardiProjectiveT W p.val
      (bernardiActualX W p.val (e z)) (bernardiActualY W p.val (e z))

structure SigmaBernardiComplex (W : WeierstrassCurve.Affine ℤ) where
  complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ))
  g₀ : PowerSeries ℂ
  cg : constantCoeff g₀ = 1
  dg : constantCoeff (derivative g₀) = 0
  f₀ : ℂ → ℂ
  df : ℂ → ℂ
  hf : ∀ z, SeriesValue z (X*g₀) (f₀ z)
  hd : ∀ z, SeriesValue z (derivative (X*g₀)) (df z)
  curv : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ e : ℂ,
      SeriesValue z (derivative (derivative (X*g₀))) e ∧
      complexChart.w z*(e*f₀ z-(df z)^2) =
        -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(f₀ z)^2
  fw : ∀ z v q, BernardiEntireIdentity f₀ df z v q

end
end Q484.Signed

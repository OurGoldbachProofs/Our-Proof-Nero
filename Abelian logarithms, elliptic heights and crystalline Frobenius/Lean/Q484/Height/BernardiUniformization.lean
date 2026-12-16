import Q484.Height.BernardiLogGlobal
import Q484.Height.BernardiInvariant
import Q484.Height.BernardiEntireFormal

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

local instance bernardiUniformPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ)


theorem bernardi_uniformization {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    (E : Option Nat.Primes → Type*) [∀ q, AddCommGroup (E q)]
    [∀ q, TopologicalSpace (E q)] [∀ q, IsTopologicalAddGroup (E q)]
    [∀ q, CompactSpace (E q)] [∀ q, T2Space (E q)] [∀ q, TotallyDisconnectedSpace (E q)]
    (loc : ∀ q, (W.map (Int.castRingHom ℚ)).Point →+ E q)
    (origin : ∀ q : Nat.Primes,
      (∀ᶠ A in comap (loc (some q)) (𝓝 0), A ≠ 0 → bernardiY A ≠ 0) ∧
      Tendsto (fun A => (bernardiX A : ℚ_[q.val]) / (bernardiY A : ℚ_[q.val]))
        (comap (loc (some q)) (𝓝 0)) (𝓝 0) ∧
      Tendsto (fun A => (bernardiY A : ℚ_[q.val])⁻¹)
        (comap (loc (some q)) (𝓝 0)) (𝓝 0))
    (L : K → K) (mulL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b)
    (z : (W.map (Int.castRingHom ℚ)).Point →+ K) (hz : Tendsto z (comap (loc none) (𝓝 0)) (𝓝 0))
    (localChart : BernardiInvariant ((bernardiCurve W).map (algebraMap ℚ K)))
    (complexChart : BernardiInvariant ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    (chart : ∀ᶠ A in comap (loc none) (𝓝 0), A ≠ 0 → z A ≠ 0 ∧
      ∃ b : K, b = ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : K) ∧ b ≠ 0 ∧
        SeriesValue (z A) localChart.t (-(bernardiX A : K)/b) ∧
        SeriesValue (z A) localChart.w (-1/b))
    (g : PowerSeries ℂ) (cg : constantCoeff g = 1) (dg : constantCoeff (derivative g) = 0)
    (curv : complexChart.w * sigmaCurv (X*g) =
      -(complexChart.t + C (((W.b₂ : ℚ)/12 : ℚ) : ℂ) * complexChart.w)*(X*g)^2)
    (f df : ℂ → ℂ) (hf : ∀ z, SeriesValue z (X*g) (f z))
    (hd : ∀ z, SeriesValue z (derivative (X*g)) (df z))
    (fw : ∀ z v q, BernardiEntireIdentity f df z v q) :
    ∃ P : PowerSeries ℚ, Nonempty (SigmaFormalChart (bernardiCurve W) P) ∧
      ∃! h : (W.map (Int.castRingHom ℚ)).Point → K,
        BernardiNormalized (bernardiHeight L bernardiX
          (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ K) P) (z B))) h := by
  obtain ⟨P,⟨d⟩⟩ := bernardi_chart_exists W
  obtain ⟨ht,hw⟩ := localChart.identify (bernardiChartMap (algebraMap ℚ K) d)
  rw [ht,hw] at chart
  refine ⟨P,⟨d⟩,bernardi_log_global W p hW E loc origin L mulL z hz d chart g cg dg ?_
    (bernardi_entire_formal _ f df hf hd fw)⟩
  rw [map_add,PowerSeries.map_C]
  exact complexChart.curvature (bernardiChartMap (algebraMap ℚ ℂ) d)
    (((W.b₂ : ℚ)/12 : ℚ) : ℂ) _ curv

end Q484.Height

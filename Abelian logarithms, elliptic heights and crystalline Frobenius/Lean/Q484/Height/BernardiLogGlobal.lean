import Q484.Height.BernardiProjectiveGlobal
import Q484.Height.BernardiLogPoint
import Q484.Height.BernardiUniqueGlobal

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

local instance bernardiLogPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ)


theorem bernardi_log_global {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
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
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    (chart : ∀ᶠ A in comap (loc none) (𝓝 0), A ≠ 0 → z A ≠ 0 ∧
      ∃ b : K, b = ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : K) ∧ b ≠ 0 ∧
        SeriesValue (z A) (bernardiChartMap (algebraMap ℚ K) d).t (-(bernardiX A : K)/b) ∧
        SeriesValue (z A) (bernardiChartMap (algebraMap ℚ K) d).w (-1/b))
    (g : PowerSeries ℂ) (cg : constantCoeff g = 1) (dg : constantCoeff (derivative g) = 0)
    (curv : X^2 * sigmaCurv (X*g) =
      -(1+X^2*PowerSeries.map (algebraMap ℚ ℂ) (P+C ((W.b₂ : ℚ)/12))) * (X*g)^2)
    (fw : ∀ a b : ℂ, ReciprocalFactor (X*g) a b) :
    ∃! h : (W.map (Int.castRingHom ℚ)).Point → K,
      BernardiNormalized (bernardiHeight L bernardiX
        (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ K) P) (z B))) h := by
  apply bernardi_unique_global
  refine bernardi_projective_global W p hW E loc origin L mulL z hz d ?_ g cg dg curv fw
  filter_upwards [chart] with A ha hn
  obtain ⟨nz,b,hb,nb,ht,hw⟩ := ha hn
  obtain ⟨he,_⟩ := bernardi_coordinates _ (AddMonoidHom.id (W.map (Int.castRingHom ℚ)).Point)
    Function.injective_id A hn
  exact ⟨nz,bernardi_log_point W hW d _ _ he.1 (z A) b hb nb ht hw⟩

end Q484.Height

import Q484.Height.BernardiChartGlobal
import Q484.Height.BernardiCoordinates
import Q484.Height.BernardiNeighborhood

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

local instance bernardiQPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ)


theorem bernardi_rational_points {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    (E : Option Nat.Primes → Type*) [∀ q, AddCommGroup (E q)]
    [∀ q, TopologicalSpace (E q)] [∀ q, IsTopologicalAddGroup (E q)]
    [∀ q, CompactSpace (E q)] [∀ q, T2Space (E q)] [∀ q, TotallyDisconnectedSpace (E q)]
    (loc : ∀ q, (W.map (Int.castRingHom ℚ)).Point →+ E q)
    (pole : ∀ q : Nat.Primes, ∀ᶠ A in comap (loc (some q)) (𝓝 0),
      A ≠ 0 → bernardiVal q.val (bernardiX A) < 0)
    (L : K → K) (mulL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b)
    (z : (W.map (Int.castRingHom ℚ)).Point →+ K) (hz : Tendsto z (comap (loc none) (𝓝 0)) (𝓝 0))
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    (chart : ∀ᶠ A in comap (loc none) (𝓝 0), A ≠ 0 → z A ≠ 0 ∧
      ∃ Q, (bernardiChartMap (algebraMap ℚ K) d).atPoint (z A) Q ∧
        sigmaPointX Q = (bernardiX A : K))
    (fw : ∀ a b : ℂ, ReciprocalFactor
      (PowerSeries.map (algebraMap ℚ ℂ) (bernardiSeries (P+C ((W.b₂ : ℚ)/12)))) a b) :
    ∃ (m : ℕ) (h : (W.map (Int.castRingHom ℚ)).Point → K), 0 < m ∧
      (∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B) ∧
      (∀ A B, heightPolar h A B = heightPolar h B A) ∧
      (∀ A B D, heightPolar h (A+B) D = heightPolar h A D + heightPolar h B D) ∧
      (∀ A B D, heightPolar h A (B+D) = heightPolar h A B + heightPolar h A D) ∧
      (∀ A, heightPolar h A A = h A) ∧
      (∀ A, h A = bernardiHeight L bernardiX
        (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ K) P) (z B))
        (m • A) / (m : K)^2) := by
  refine bernardi_chart_global p W hW (AddMonoidHom.id (W.map (Int.castRingHom ℚ)).Point) Function.injective_id
    bernardiX bernardiY (bernardi_coordinates _ (AddMonoidHom.id (W.map (Int.castRingHom ℚ)).Point) Function.injective_id) E loc ?_
    L mulL z d (bernardi_neighborhood_small _ _ hz chart) fw
  intro q
  obtain ⟨U,hu,h⟩ := bernardi_neighborhood _ (pole q)
  exact ⟨U,hu,fun A ha hm => h A hm ha⟩

end Q484.Height

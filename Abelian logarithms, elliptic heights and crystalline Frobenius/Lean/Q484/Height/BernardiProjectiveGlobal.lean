import Q484.Height.BernardiRationalPoints
import Q484.Height.BernardiPoleProjective
import Q484.Height.BernardiClassical
namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

local instance bernardiProjectivePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ)


theorem bernardi_projective_global {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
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
      ∃ Q, (bernardiChartMap (algebraMap ℚ K) d).atPoint (z A) Q ∧
        sigmaPointX Q = (bernardiX A : K))
    (g : PowerSeries ℂ) (cg : constantCoeff g = 1) (dg : constantCoeff (derivative g) = 0)
    (curv : X^2 * sigmaCurv (X*g) =
      -(1+X^2*PowerSeries.map (algebraMap ℚ ℂ) (P+C ((W.b₂ : ℚ)/12))) * (X*g)^2)
    (fw : ∀ a b : ℂ, ReciprocalFactor (X*g) a b) :
    ∃ (m : ℕ) (h : (W.map (Int.castRingHom ℚ)).Point → K), 0 < m ∧
      (∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B) ∧
      (∀ A B, heightPolar h A B = heightPolar h B A) ∧
      (∀ A B D, heightPolar h (A+B) D = heightPolar h A D + heightPolar h B D) ∧
      (∀ A B D, heightPolar h A (B+D) = heightPolar h A B + heightPolar h A D) ∧
      (∀ A, heightPolar h A A = h A) ∧
      (∀ A, h A = bernardiHeight L bernardiX
        (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ K) P) (z B))
        (m • A) / (m : K)^2) := by
  refine bernardi_rational_points W p hW E loc ?_ L mulL z hz d chart
    (bernardi_classical_factor _ g cg dg curv fw)
  intro q
  obtain ⟨hy,hr,hs⟩ := origin q
  refine bernardi_pole_projective q.val _ (W.map (Int.castRingHom ℚ)) bernardiX bernardiY
    _ _ hr hs hy ?_ (Eventually.of_forall fun _ _ => rfl) (Eventually.of_forall fun _ _ => rfl)
  apply Eventually.of_forall
  intro A ha
  obtain ⟨h,_⟩ := bernardi_coordinates _ (AddMonoidHom.id (W.map (Int.castRingHom ℚ)).Point)
    Function.injective_id A ha
  exact h.1

end Q484.Height

import Q484.Height.BernardiGlobal
import Q484.Height.BernardiDisc
import Q484.Height.BernardiChartMap
import Q484.Height.BernardiChartQ
import Q484.Height.BernardiRationalSeries
import Q484.Height.BernardiBad
import Q484.Height.BernardiIndependent

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed WeierstrassCurve.Affine

local instance bernardiLocalPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- A local logarithm parametrization in the completed-square equation.
The analytic neighborhood can be shrunk before taking a common multiple. -/
theorem bernardi_chart_global {K G : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [AddCommGroup G] [AddGroup.FG G]
    (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
    (f : G →+ (W.map (Int.castRingHom ℚ)).Point)
    (hf : Function.Injective f) (x y : G → ℚ)
    (hxy : ∀ A, A ≠ 0 → ∃ h : (W.map (Int.castRingHom ℚ)).Nonsingular (x A) (y A),
      f A = Point.some _ _ h)
    (E : Option Nat.Primes → Type*) [∀ q, AddCommGroup (E q)]
    [∀ q, TopologicalSpace (E q)] [∀ q, IsTopologicalAddGroup (E q)]
    [∀ q, CompactSpace (E q)] (loc : ∀ q, G →+ E q)
    (pole : ∀ q : Nat.Primes, ∃ U : AddSubgroup (E (some q)), IsOpen (U : Set (E (some q))) ∧
      ∀ A, A ≠ 0 → loc (some q) A ∈ U → bernardiVal q.val (x A) < 0)
    (L : K → K) (mulL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b)
    (z : G →+ K)
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    (chart : ∀ V ∈ 𝓝 (0 : K), ∃ U : AddSubgroup (E none), IsOpen (U : Set (E none)) ∧
      ∀ A, loc none A ∈ U → A ≠ 0 → z A ∈ V ∧ z A ≠ 0 ∧
        ∃ Q, (bernardiChartMap (algebraMap ℚ K) d).atPoint (z A) Q ∧ sigmaPointX Q = (x A : K))
    (fw : ∀ a b : ℂ, ReciprocalFactor
      (PowerSeries.map (algebraMap ℚ ℂ) (bernardiSeries (P+C ((W.b₂ : ℚ)/12)))) a b) :
    ∃ (m : ℕ) (h : G → K), 0 < m ∧
      (∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B) ∧
      (∀ A B, heightPolar h A B = heightPolar h B A) ∧
      (∀ A B D, heightPolar h (A+B) D = heightPolar h A D + heightPolar h B D) ∧
      (∀ A B D, heightPolar h A (B+D) = heightPolar h A B + heightPolar h A D) ∧
      (∀ A, heightPolar h A A = h A) ∧
      (∀ A, h A = bernardiHeight L x (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ K) P) (z B))
        (m • A) / (m : K)^2) := by
  let D := bernardiChartMap (algebraMap ℚ K) d
  have h1 : ((bernardiCurve W).map (algebraMap ℚ K)).a₁ = 0 := by
    simp [bernardiCurve,WeierstrassCurve.map]
  have h3 : ((bernardiCurve W).map (algebraMap ℚ K)).a₃ = 0 := by
    simp [bernardiCurve,WeierstrassCurve.map]
  have ev := (D.bounds p h1 h3).1
  have hv := bernardi_disc_values p D h1 h3
  obtain ⟨U,hu,small⟩ := chart _ hv
  obtain ⟨bad,good⟩ := bernardi_bad W hW
  choose C hc hp using pole
  let j : Option (↥bad) → Option Nat.Primes := Option.map Subtype.val
  let H : ∀ i, AddSubgroup (E (j i))
    | none => U
    | some q => C q.val
  have hop : ∀ i, IsOpen (H i : Set (E (j i))) := by
    rintro (_|q)
    · exact hu
    · exact hc q.val
  have coord (A : G) (ha : loc none A ∈ U) (hn : A ≠ 0) :
      SeriesValue (z A) (1+X^2*PowerSeries.map (algebraMap ℚ K) P) ((z A)^2*(x A : K)) := by
    obtain ⟨hv',hz,Q,hq,hx⟩ := small A ha hn
    rw [← hx]
    exact (hv' hz).2.2 Q hq
  obtain ⟨m,h,hm,q,s,l,r,e,val,_⟩ := bernardi_global W f hf x y hxy bad good
    (fun A => loc none A ∈ U) (fun i => E (j i)) (fun i => loc (j i)) H hop
    (fun _ h => h) (fun i => hp i.val) L mulL z
    (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ K) P) (z B)) _ ev
    (fun A ha hn => (small A ha hn).2.1)
    (fun A ha hn => ((small A ha hn).1 (small A ha hn).2.1).1)
    (fun A ha hn => ((small A ha hn).1 (small A ha hn).2.1).2.1)
    coord (RingHom.id K) (bernardi_rational_series P W.b₂ fw)
  exact ⟨m,h,hm,q,s,l,r,e,val⟩

end Q484.Height

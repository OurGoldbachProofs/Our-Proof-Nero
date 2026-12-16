import Q484.Signed.SigmaBernardiInput

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.Mixed Filter Topology PowerSeries
open scoped Classical
noncomputable section

local instance bernardiInputPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) (E' : WeierstrassCurve K)
    [∀ q, TopologicalSpace (bernardiFibre W q)]

variable {W p K F E'} (D : SigmaBernardiData W p K F E')
    (g : Kˣ →* Multiplicative K) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)

namespace SigmaBernardiData

def degree : ℕ := @Fintype.card _ D.isog.kernel

def logK (L : bernardiFibre W p →+ ℚ_[p.val]) :
    (W.map (Int.castRingHom ℚ)).Point →+ K :=
  (algebraMap ℚ_[p.val] K).toAddMonoidHom.comp (L.comp (bernardiActualPoint W p.val))

def condition (L : bernardiFibre W p →+ ℚ_[p.val]) (l : F)
    (B : (W.map (Int.castRingHom ℚ)).Point) (d : F) : Prop :=
  letI := D.isog.kernel
  let target := Classical.choice (sigma_formal_chart_exists E' h1' h3').choose_spec
  let P := bernardiShortPoint W D.hW K B
  target.atPoint ((l : K) * logK (W := W) (p := p) (K := K) L B) (D.isog.φ P) ∧
    ‖(d : K)‖ = ‖(l : K) * logK (W := W) (p := p) (K := K) L B‖ ∧
    (d : K)^2 = ((l : K)^2 * ∏ T ∈ (Finset.univ : Finset D.isog.φ.ker).erase 0,
      (sigmaPointX P - sigmaPointX (T : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Point))) *
      (Nat.sqrt (bernardiX B).den : K)^(2 * D.degree)

def value (L : bernardiFibre W p →+ ℚ_[p.val]) (l : F)
    (B : (W.map (Int.castRingHom ℚ)).Point) (d : F) : K :=
  2 * bernardiUpperLog g ((d : K) / bernardiSum
    (sigma_formal_chart_exists E' h1' h3').choose
    ((l : K) * logK (W := W) (p := p) (K := K) L B))

end SigmaBernardiData

set_option maxHeartbeats 5000000 in
structure SigmaBernardiResult (D : SigmaBernardiData W p K F E')
    (g : Kˣ →* Multiplicative K) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0) where
  L : bernardiFibre W p →+ ℚ_[p.val]
  continuous : Continuous L
  inverse : ∀ᶠ t in 𝓝 0, L (D.padic.e t) = t
  h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]
  normalized : ∃ (P : PowerSeries ℚ) (f : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val]),
    Nonempty (SigmaFormalChart (bernardiCurve W) P) ∧
    NormalizedLog p.val (RingHom.id ℚ_[p.val]) f ∧
    BernardiNormalized (bernardiHeight (bernardiLogValue f) bernardiX
      (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) P)
        (L (bernardiActualPoint W p.val B)))) h
  l : F
  μ : F
  l_ne : l ≠ 0
  differential : sigmaInvariantForm K D.isog.x D.isog.y = (l : K) • sigmaInvariantForm K
    (traceGenericX ((bernardiCurve W).map (algebraMap ℚ K)).toAffine)
    (traceGenericY ((bernardiCurve W).map (algebraMap ℚ K)).toAffine)
  localData : ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m →
    ∀ B : (W.map (Int.castRingHom ℚ)).Point, m • B ≠ 0 →
      ∃ d : F, D.condition h1' h3' L l (m • B) d ∧
        SigmaBernardiData.value (W := W) (p := p) g h1' h3' L l (m • B) d =
          (m : K)^2 * ((D.degree : K) * algebraMap ℚ_[p.val] K (h B) +
            (l : K) * (μ : K) * (SigmaBernardiData.logK (W := W) (p := p) (K := K) L B)^2)

namespace SigmaBernardiResult
variable {D g h1' h3'} (R : SigmaBernardiResult D g h1' h3')

def q := SigmaBernardiData.logK (W := W) (p := p) (K := K) R.L

def height (B : (W.map (Int.castRingHom ℚ)).Point) := algebraMap ℚ_[p.val] K (R.h B)

def good := D.condition h1' h3' R.L R.l

def val := SigmaBernardiData.value (W := W) (p := p) g h1' h3' R.L R.l

def r (_R : SigmaBernardiResult D g h1' h3') := D.degree

theorem r_ne : (R.r : F) ≠ 0 := by
  letI := D.isog.kernel
  exact Nat.cast_ne_zero.mpr (Fintype.card_pos (α := D.isog.φ.ker)).ne'

end SigmaBernardiResult

end
end Q484.Signed

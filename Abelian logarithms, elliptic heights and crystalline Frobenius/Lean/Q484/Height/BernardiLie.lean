import Q484.Height.BernardiAnalytic
import Q484.Height.BernardiPadic
import Q484.Height.BernardiLocalLog

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

local instance bernardiLiePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ)


theorem bernardi_lie (p : ℕ) [Fact p.Prime]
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

    (U : AddSubgroup (E none)) (hu : IsOpen (U : Set (E none)))
    (l : E none → ℚ_[p]) (hl : Tendsto l (𝓝 0) (𝓝 0))
    (ha : ∀ x ∈ U, ∀ y ∈ U, l (x+y) = l x + l y)
    (localChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])))
    (complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    (chart : ∀ᶠ A in comap (loc none) (𝓝 0), A ≠ 0 →
      ∃ b : ℚ_[p], b = ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : ℚ_[p]) ∧
        localChart.t (l (loc none A))*b = -(bernardiX A : ℚ_[p]) ∧
        localChart.w (l (loc none A))*b = -1)
    (g : PowerSeries ℂ) (cg : constantCoeff g = 1) (dg : constantCoeff (derivative g) = 0)
    (f df : ℂ → ℂ) (hf : ∀ z, SeriesValue z (X*g) (f z))
    (hd : ∀ z, SeriesValue z (derivative (X*g)) (df z))
    (curv : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ e : ℂ,
      SeriesValue z (derivative (derivative (X*g))) e ∧
      complexChart.w z*(e*f z-(df z)^2) =
        -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(f z)^2)
    (fw : ∀ z v q, BernardiEntireIdentity f df z v q) :
    ∃ z : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p],
      (∀ A, loc none A ∈ U → z A = l (loc none A)) ∧ Tendsto z (comap (loc none) (𝓝 0)) (𝓝 0) ∧
    ∃ L : ℚ_[p] → ℚ_[p], (∃ l : ℚ_[p]ˣ →* Multiplicative ℚ_[p], Q484.Mixed.NormalizedLog p (RingHom.id ℚ_[p]) l ∧ L = bernardiLogValue l) ∧ L p = 0 ∧ (∀ᶠ x : ℚ_[p] in 𝓝 0, L (NormedSpace.exp x) = x) ∧
      (∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b) ∧
      ∃ P : PowerSeries ℚ, Nonempty (SigmaFormalChart (bernardiCurve W) P) ∧
        ∃! h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p],
          BernardiNormalized (bernardiHeight L bernardiX
            (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p]) P) (z B))) h := by
  obtain ⟨z,⟨hz,eq⟩,_⟩ := bernardi_local_log (loc none) U hu l hl ha
  refine ⟨z,eq,hz,bernardi_padic W p hW E loc origin z hz localChart.toInvariant
    complexChart.toInvariant ?_ g cg dg f df hf hd ?_ fw⟩
  · have ht : Tendsto (loc none) (comap (loc none) (𝓝 0)) (𝓝 0) := tendsto_comap
    filter_upwards [chart,hz.eventually localChart.values,ht (hu.mem_nhds U.zero_mem)]
      with A hc hv hU hn
    obtain ⟨b,hb,tx,wy⟩ := hc hn
    rw [← eq A hU] at tx wy
    have nb : b ≠ 0 := by intro h; simp [h] at wy
    have nz : z A ≠ 0 := by intro h; simp [h,localChart.zero_w] at wy
    refine ⟨nz,b,hb,nb,?_,?_⟩
    · rw [← (eq_div_iff nb).mpr tx]
      exact hv.1
    · rw [← (eq_div_iff nb).mpr wy]
      exact hv.2.1
  · filter_upwards [curv,complexChart.values] with u hc hv
    obtain ⟨e,he,h⟩ := hc
    exact ⟨_,_,e,hv.1,hv.2.1,he,h⟩

end Q484.Height

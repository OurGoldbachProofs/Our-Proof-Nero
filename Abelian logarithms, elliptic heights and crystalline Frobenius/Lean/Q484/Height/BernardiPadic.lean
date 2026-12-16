import Q484.Height.BernardiUniformization
import Q484.Height.BernardiBranch
import Q484.Height.BernardiLogValue
import Q484.Height.BernardiComplexCurv

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

local instance bernardiPadicPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ)


theorem bernardi_padic (p : ℕ) [Fact p.Prime]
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

    (z : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p]) (hz : Tendsto z (comap (loc none) (𝓝 0)) (𝓝 0))
    (localChart : BernardiInvariant ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])))
    (complexChart : BernardiInvariant ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    (chart : ∀ᶠ A in comap (loc none) (𝓝 0), A ≠ 0 → z A ≠ 0 ∧
      ∃ b : ℚ_[p], b = ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : ℚ_[p]) ∧ b ≠ 0 ∧
        SeriesValue (z A) localChart.t (-(bernardiX A : ℚ_[p])/b) ∧
        SeriesValue (z A) localChart.w (-1/b))
    (g : PowerSeries ℂ) (cg : constantCoeff g = 1) (dg : constantCoeff (derivative g) = 0)
    (f df : ℂ → ℂ) (hf : ∀ z, SeriesValue z (X*g) (f z))
    (hd : ∀ z, SeriesValue z (derivative (X*g)) (df z))
    (curv : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ t w e : ℂ,
      SeriesValue z complexChart.t t ∧ SeriesValue z complexChart.w w ∧
      SeriesValue z (derivative (derivative (X*g))) e ∧
      w*(e*f z-(df z)^2) = -(t+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*w)*(f z)^2)
    (fw : ∀ z v q, BernardiEntireIdentity f df z v q) :
    ∃ L : ℚ_[p] → ℚ_[p], (∃ l : ℚ_[p]ˣ →* Multiplicative ℚ_[p], Q484.Mixed.NormalizedLog p (RingHom.id ℚ_[p]) l ∧ L = bernardiLogValue l) ∧ L p = 0 ∧ (∀ᶠ x : ℚ_[p] in 𝓝 0, L (NormedSpace.exp x) = x) ∧
      (∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b) ∧
      ∃ P : PowerSeries ℚ, Nonempty (SigmaFormalChart (bernardiCurve W) P) ∧
        ∃! h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p],
          BernardiNormalized (bernardiHeight L bernardiX
            (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p]) P) (z B))) h := by
  obtain ⟨l,hl,_⟩ := bernardi_log_exists_unique p
  obtain ⟨hp,he⟩ := bernardiLogValue_normalized l hl
  refine ⟨bernardiLogValue l,⟨l,hl,rfl⟩,hp,he,bernardiLogValue_mul l,
    bernardi_uniformization W p hW E loc origin _ (bernardiLogValue_mul l) z hz
      localChart complexChart chart g cg dg ?_ f df hf hd fw⟩
  apply bernardi_complex_curv
  filter_upwards [curv] with u hu
  obtain ⟨t,w,e,ht,hw,he,eq⟩ := hu
  exact ⟨t,w,f u,df u,e,ht,hw,hf u,hd u,he,eq⟩

end Q484.Height

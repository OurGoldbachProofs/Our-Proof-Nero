import Q484.Height.BernardiActualLie
import Q484.Height.BernardiActualTopology
import Q484.Height.BernardiExpCoordinate
import Q484.Height.BernardiUpperExist

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed
open scoped Classical

local instance bernardiExpPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem bernardi_actual_exp (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
    [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
    [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
    (lift : ∀ q : Nat.Primes, ∃ x y z : bernardiFibre W q → ℚ_[q.val],
      ContinuousAt x 0 ∧ ContinuousAt y 0 ∧ ContinuousAt z 0 ∧
      x 0 = 0 ∧ y 0 ≠ 0 ∧ z 0 = 0 ∧
      ∀ᶠ A in 𝓝 0, A ≠ 0 → z A ≠ 0 ∧
        x A = bernardiActualX W q.val A * z A ∧ y A = bernardiActualY W q.val A * z A)
    (e : ℚ_[p.val] → bernardiFibre W p)
    (he : Filter.map e (𝓝 0) = 𝓝 0)
    (ha : ∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2)
    (a : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])))
    (ht : ∀ᶠ z in 𝓝 0, a.t z = bernardiProjectiveT W p.val
      (bernardiActualX W p.val (e z)) (bernardiActualY W p.val (e z)))
    (complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    (g : PowerSeries ℂ) (cg : constantCoeff g = 1) (dg : constantCoeff (derivative g) = 0)
    (f df : ℂ → ℂ) (hf : ∀ z, SeriesValue z (X*g) (f z))
    (hd : ∀ z, SeriesValue z (derivative (X*g)) (df z))
    (curv : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ u : ℂ,
      SeriesValue z (derivative (derivative (X*g))) u ∧
      complexChart.w z*(u*f z-(df z)^2) =
        -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(f z)^2)
    (fw : ∀ z v q, BernardiEntireIdentity f df z v q) :
    ∃ (P : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) P)
      (z : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        z A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      Tendsto z (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) ∧
    ∃ L : ℚ_[p.val] → ℚ_[p.val],
      (∃ l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val],
        Q484.Mixed.NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧ L = bernardiLogValue l) ∧
      ∃! h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val],
        BernardiNormalized (bernardiHeight L bernardiX
          (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) P) (z B))) h := by
  have origin (q : Nat.Primes) : BernardiOrigin W q.val := by
    obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hl⟩ := lift q
    exact bernardi_actual_topology W q.val x y z cx cy cz hx hy hz hl
  obtain ⟨P,⟨d⟩⟩ := bernardi_chart_exists W
  exact ⟨P,d,bernardi_actual_lie W p hW origin d
    (bernardi_exp_coordinate W p.val d (origin p) e he ha a ht)
    complexChart g cg dg f df hf hd curv fw⟩

end Q484.Height

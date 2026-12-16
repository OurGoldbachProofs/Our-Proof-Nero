import Q484.Height.BernardiActualLog
import Q484.Height.BernardiLocalOpen
import Q484.Height.BernardiLie

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed
open scoped Classical

local instance bernardiFibrePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ)

abbrev bernardiFibre (q : Nat.Primes) := (W.map (Int.castRingHom ℚ_[q.val])).Point

theorem bernardi_actual_lie (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
    [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
    [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
    (origin : ∀ q : Nat.Primes, BernardiOrigin W q.val)
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    (ha : ∀ᶠ a : bernardiFibre W p × bernardiFibre W p in 𝓝 0,
      bernardiActualLog W p.val d (a.1+a.2) =
        bernardiActualLog W p.val d a.1 + bernardiActualLog W p.val d a.2)
    (complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    (g : PowerSeries ℂ) (cg : constantCoeff g = 1) (dg : constantCoeff (derivative g) = 0)
    (f df : ℂ → ℂ) (hf : ∀ z, SeriesValue z (X*g) (f z))
    (hd : ∀ z, SeriesValue z (derivative (X*g)) (df z))
    (curv : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ e : ℂ,
      SeriesValue z (derivative (derivative (X*g))) e ∧
      complexChart.w z*(e*f z-(df z)^2) =
        -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(f z)^2)
    (fw : ∀ z v q, BernardiEntireIdentity f df z v q) :
    ∃ z : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val],
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        z A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      Tendsto z (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) ∧
    ∃ L : ℚ_[p.val] → ℚ_[p.val],
      (∃ l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val],
        Q484.Mixed.NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧ L = bernardiLogValue l) ∧
      ∃! h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val],
        BernardiNormalized (bernardiHeight L bernardiX
          (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) P) (z B))) h := by
  obtain ⟨U,hu,add⟩ := bernardi_local_open _ ha
  obtain ⟨hl,hc⟩ := bernardi_actual_log W p.val d (origin p)
  obtain ⟨z,eq,hz,L,hL,_,_,_,Q,⟨d'⟩,hh⟩ := bernardi_lie W p.val hW
    (fun q => bernardiFibre W (q.getD p))
    (fun q => bernardiActualPoint W (q.getD p).val)
    (fun q => bernardi_actual_origin W q.val (origin q))
    U hu _ hl add _ complexChart hc g cg dg f df hf hd curv fw
  have hP := (bernardi_log_chart_eq d d').2.2
  subst Q
  refine ⟨z,?_,hz,L,hL,hh⟩
  have ht : Tendsto (bernardiActualPoint W p.val)
      (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) := tendsto_comap
  filter_upwards [ht (hu.mem_nhds U.zero_mem)] with A hA
  exact eq A hA

end Q484.Height

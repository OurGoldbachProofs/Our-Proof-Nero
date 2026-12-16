import Q484.HeightFull.BernardiSigma
import Q484.Height.BernardiActualExp

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed Q484.Mixed
open scoped Classical

variable {K I : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [LinearOrder I]

/-- Use the rational height and logarithm produced by bernardi_actual_exp.
The two branches of logarithm are compatible by normalization. -/
theorem bernardi_actual_grid_formula (F : Type) [Field F] [CharZero F] [Algebra F K]
    (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    [IsTopologicalAddGroup (W.map (Int.castRingHom ℚ_[p])).Point]
    [CompactSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    [T2Space (W.map (Int.castRingHom ℚ_[p])).Point]
    [TotallyDisconnectedSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    (origin : BernardiOrigin W p)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (z : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p])
    (eq : ∀ᶠ A in comap (bernardiActualPoint W p) (𝓝 0),
      z A = bernardiActualLog W p d (bernardiActualPoint W p A))
    (L : ℚ_[p] → ℚ_[p])
    (hL : ∃ f : ℚ_[p]ˣ →* Multiplicative ℚ_[p],
      NormalizedLog p (RingHom.id ℚ_[p]) f ∧ L = bernardiLogValue f)
    (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p])
    (hh : BernardiNormalized (bernardiHeight L bernardiX
      (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p]) R) (z B))) h)
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p (RingHom.id K) g)
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (nt : ∀ m : ℕ, 0 < m → ∀ i j, m • P i ≠ 0 ∧ m • (P i + P j) ≠ 0) :
    let q := (algebraMap ℚ_[p] K).toAddMonoidHom.comp z
    let H := fun A => algebraMap ℚ_[p] K (h A)
    let σ := fun A => bernardiSum (PowerSeries.map (algebraMap ℚ K) R + C ((W.b₂ : K)/12)) (q A)
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m → n ∣ m → ∀ (t : I → K) (j : PairIndex I),
      algebraMap F K ((m : F)^2) * bernardiGridHeight H P (pairIndexEquiv I j) =
        bernardiGridMark (bernardiUpperLog g) bernardiX σ q P m t j -
        t j.val.1 * (algebraMap F K (m : F) * q (P j.val.2)) -
        algebraMap F K ((W.b₂ : F)/12) * (algebraMap F K (m : F) * q (P j.val.1)) *
          (algebraMap F K (m : F) * q (P j.val.2)) := by
  intro q H σ
  obtain ⟨ht,hv⟩ := bernardi_actual_log W p d origin
  have hz : Tendsto z (comap (bernardiActualPoint W p) (𝓝 0)) (𝓝 0) :=
    (ht.comp (show Tendsto (bernardiActualPoint W p) (comap (bernardiActualPoint W p) (𝓝 0)) (𝓝 0) from tendsto_comap)).congr' (eq.mono fun _ he => he.symm)
  obtain ⟨f,hf,rfl⟩ := hL
  have upper := bernardi_upper p K f g hf hg (bernardiActualPoint W p) z hz
    (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)
    (by change algebraMap ℚ ℚ_[p] 0 = 0; exact map_zero _)
    (by change algebraMap ℚ ℚ_[p] 0 = 0; exact map_zero _) bernardiX hh
  have ep : PowerSeries.map (algebraMap ℚ_[p] K) (PowerSeries.map (algebraMap ℚ ℚ_[p]) R) =
      PowerSeries.map (algebraMap ℚ K) R := by
    ext n
    simp only [coeff_map]
    simp
  rw [ep] at upper
  refine bernardi_sigma_grid_formula F p (bernardiActualPoint W p) (bernardiUpperLog g)
    (bernardiUpperLog_mul g) (bernardiUpperLog_exp p g hg) bernardiX H q
    (bernardiChartMap (algebraMap ℚ K) d)
    (by change algebraMap ℚ K 0 = 0; exact map_zero _)
    (by change algebraMap ℚ K 0 = 0; exact map_zero _) upper ?_ ?_ W.b₂ P nt
  · have tc := (continuous_algebraMap ℚ_[p] K).tendsto 0
    rw [map_zero] at tc
    exact tc.comp hz
  · filter_upwards [eq,hv] with A he ha hn
    change algebraMap ℚ_[p] K (z A) ≠ 0
    rw [map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective,he]
    obtain ⟨b,_,_,hb⟩ := ha hn
    intro hzero
    rw [hzero,BernardiAnalytic.zero_w,zero_mul] at hb
    exact neg_ne_zero.mpr one_ne_zero hb.symm

end Q484.Height



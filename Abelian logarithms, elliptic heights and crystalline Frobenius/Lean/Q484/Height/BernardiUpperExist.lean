import Q484.Height.BernardiUpperPair


namespace Q484.Height
open Filter Topology PowerSeries Q484.Mixed Q484.Signed

theorem bernardi_upper_exist (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K]
    [NormedAlgebra ℚ_[p] K] [CharZero K] [CompleteSpace K]
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p (RingHom.id K) g)
    (L : ℚ_[p] → ℚ_[p])
    (hl : ∃ f : ℚ_[p]ˣ →* Multiplicative ℚ_[p],
      NormalizedLog p (RingHom.id ℚ_[p]) f ∧ L = bernardiLogValue f)
    {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (W : WeierstrassCurve.Affine ℤ) (loc : (W.map (Int.castRingHom ℚ)).Point →+ E)
    (z : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p]) (hz : Tendsto z (comap loc (𝓝 0)) (𝓝 0))
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    {h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p]}
    (hh : BernardiNormalized (bernardiHeight L bernardiX
      (fun A => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p]) P) (z A))) h) :
    ∃! H : (W.map (Int.castRingHom ℚ)).Point → K,
      BernardiNormalized (bernardiHeight (bernardiUpperLog g) bernardiX
        (fun A => bernardiSum (PowerSeries.map (algebraMap ℚ K) P)
          (algebraMap ℚ_[p] K (z A)))) H := by
  obtain ⟨f,hf,rfl⟩ := hl
  have e := bernardi_upper p K f g hf hg loc z hz (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)
    (by change algebraMap ℚ ℚ_[p] 0 = 0; exact map_zero _) (by change algebraMap ℚ ℚ_[p] 0 = 0; exact map_zero _)
    bernardiX hh
  have ep : PowerSeries.map (algebraMap ℚ_[p] K) (PowerSeries.map (algebraMap ℚ ℚ_[p]) P) =
      PowerSeries.map (algebraMap ℚ K) P := by
    ext n
    simp only [coeff_map]
    simp
  rw [ep] at e
  exact ⟨_, e, fun _ hH => hH.unique e⟩

theorem bernardi_upper_exist_pair (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K]
    [NormedAlgebra ℚ_[p] K] [CharZero K] [CompleteSpace K]
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p (RingHom.id K) g)
    (L : ℚ_[p] → ℚ_[p])
    (hl : ∃ f : ℚ_[p]ˣ →* Multiplicative ℚ_[p],
      NormalizedLog p (RingHom.id ℚ_[p]) f ∧ L = bernardiLogValue f)
    {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (W : WeierstrassCurve.Affine ℤ) (loc : (W.map (Int.castRingHom ℚ)).Point →+ E)
    (z : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p]) (hz : Tendsto z (comap loc (𝓝 0)) (𝓝 0))
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    {h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p]}
    (hh : BernardiNormalized (bernardiHeight L bernardiX
      (fun A => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p]) P) (z A))) h) :
    ∃! H : (W.map (Int.castRingHom ℚ)).Point → K,
      BernardiNormalized (bernardiHeight (bernardiUpperLog g) bernardiX
        (fun A => bernardiSum (PowerSeries.map (algebraMap ℚ K) P)
          (algebraMap ℚ_[p] K (z A)))) H ∧
      ∀ A B, heightPolar H A B = algebraMap ℚ_[p] K (heightPolar h A B) := by
  obtain ⟨H,hH,hu⟩ := bernardi_upper_exist p K g hg L hl W loc z hz d hh
  exact ⟨H, ⟨hH, (bernardi_upper_pair p K g hg L hl W loc z hz d hh hH).2⟩,
    fun J hJ => hu J hJ.1⟩

end Q484.Height

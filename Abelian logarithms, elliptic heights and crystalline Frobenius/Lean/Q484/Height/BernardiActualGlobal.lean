import Q484.Height.BernardiActualLie
import Q484.Height.BernardiExpCoordinate
import Q484.Rank.GlobalExpLog

namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical

theorem bernardi_actual_global (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    [IsTopologicalAddGroup (W.map (Int.castRingHom ℚ_[p])).Point]
    [CompactSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    [T2Space (W.map (Int.castRingHom ℚ_[p])).Point]
    [TotallyDisconnectedSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    (origin : BernardiOrigin W p)
    (e : ℚ_[p] → (W.map (Int.castRingHom ℚ_[p])).Point)
    (he : Filter.map e (𝓝 0) = 𝓝 0)
    (ha : ∀ᶠ z : ℚ_[p] × ℚ_[p] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2)
    (a : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])))
    (ht : ∀ᶠ z in 𝓝 0, a.t z = bernardiProjectiveT W p
      (bernardiActualX W p (e z)) (bernardiActualY W p (e z)))
    (z : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p])
    (hz : ∀ᶠ A in comap (bernardiActualPoint W p) (𝓝 0),
      z A = bernardiActualLog W p d (bernardiActualPoint W p A)) :
    ∃ L : (W.map (Int.castRingHom ℚ_[p])).Point →+ ℚ_[p],
      Continuous L ∧ (∀ᶠ x in 𝓝 0, L (e x) = x) ∧ z = L.comp (bernardiActualPoint W p) := by
  obtain ⟨U,hu,add⟩ := bernardi_local_open _ (bernardi_exp_coordinate W p d origin e he ha a ht)
  have h0 : bernardiActualLog W p d 0 = 0 := by
    have h := add 0 U.zero_mem 0 U.zero_mem
    simpa using h.symm
  have hc : ContinuousAt (bernardiActualLog W p d) 0 := by
    rw [ContinuousAt,h0]
    exact (bernardi_actual_log W p d origin).1
  obtain ⟨L,hL,eq⟩ := Q484.Rank.globalExpLog U hu _ add hc
  refine ⟨L,hL,?_,?_⟩
  · let D := bernardiChartMap (algebraMap ℚ ℚ_[p]) d
    have ev : ∀ᶠ x in 𝓝 0, e x ∈ U := by
      have te : Tendsto e (𝓝 0) (𝓝 0) := he.le
      exact te (hu.mem_nhds U.zero_mem)
    filter_upwards [ev,ht,bernardi_analytic_identity a D,(bernardiInverseT_spec p D).2.2.2]
      with x hx htx hi inv
    have hv : L (e x) = bernardiActualLog W p d (e x) := eq _ hx
    rw [hv,bernardiActualLog,← htx,hi.1]
    exact inv
  · obtain ⟨V,hv,agree⟩ := bernardi_neighborhood (bernardiActualPoint W p) hz
    let H := (U ⊓ V).comap (bernardiActualPoint W p)
    letI : H.FiniteIndex := bernardi_comap_finiteIndex (bernardiActualPoint W p) (U ⊓ V)
      (hu.inter hv)
    obtain ⟨m,hm,mem⟩ := Q484.Signed.common_local_multiple
      (A := fun _ : Unit => (W.map (Int.castRingHom ℚ)).Point) (fun _ => H)
    ext A
    have hmA : bernardiActualPoint W p (m • A) ∈ U ⊓ V := mem () A
    apply mul_left_cancel₀ (show (m : ℚ_[p]) ≠ 0 by exact_mod_cast hm.ne')
    rw [← nsmul_eq_mul,← nsmul_eq_mul,← map_nsmul,← map_nsmul]
    exact (agree _ hmA.2).trans (eq _ hmA.1).symm

end Q484.Height

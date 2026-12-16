import Q484.HeightFull.BernardiGrid
import Q484.Height.BernardiDisc
import Q484.Height.BernardiShift
import Q484.Signed.SigmaExpRadius
import Q484.Signed.SigmaUpperLog

namespace Q484.Height
open Filter Topology PowerSeries Q484.Signed
noncomputable section
variable {K I : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [LinearOrder I]

/-- Both directions of the formal translation are used. The negative
translation first gives convergence of the shifted series. -/
theorem bernardi_shift_on_disc (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve K} {R : PowerSeries K} (chart : SigmaFormalChart W R)
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (c : K) :
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 →
      bernardiSum (R + C c) z ≠ 0 ∧ NormedSpace.exp (c*z^2/2) ≠ 0 ∧
      bernardiSum R z = bernardiSum (R + C c) z * NormedSpace.exp (c*z^2/2) := by
  have small (a : K) : ∀ᶠ z : K in 𝓝 0, (p : ℝ) * ‖a*z^2/2‖ < 1/2 :=
    (show Continuous (fun z : K => (p : ℝ) * ‖a*z^2/2‖) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds (by norm_num))
  have even := (chart.bounds p h1 h3).1
  have even' : sigmaEven (R + C c) := by
    intro i hi
    have hn : i ≠ 0 := by obtain ⟨j,hj⟩ := hi; omega
    simp [even i hi, coeff_C, hn, Ne.symm hn]
  have neg := bernardi_shift even' (-c)
  rw [map_neg, add_neg_cancel_right] at neg
  filter_upwards [bernardi_disc_values p chart h1 h3, small c, small (-c)]
    with z h hz hn hne
  obtain ⟨hs,hv,_⟩ := h hne
  have H : SeriesValue z (sigmaExp (-c)) (NormedSpace.exp (-c*z^2/2)) := by
    have habs := (sigmaExp_radius p (-c) z hn).1
    refine ⟨?_,habs⟩
    rw [← sigmaExp_tsum]
    exact habs.of_norm.hasSum
  have shifted := H.mul hv
  rw [← neg] at shifted
  have val : SeriesValue z (bernardiSeries (R+C c)) (bernardiSum (R+C c) z) :=
    ⟨shifted.1.summable.hasSum, shifted.2⟩
  have eq := sigma_evaluation (bernardi_shift even c) hv.1 val.1
    (sigmaExp_radius p c z hz).1 val.2
  rw [mul_comm] at eq
  have nz := mul_ne_zero_iff.mp (eq ▸ hs : bernardiSum (R+C c) z * NormedSpace.exp (c*z^2/2) ≠ 0)
  exact ⟨nz.1,nz.2,eq⟩

variable {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M]

theorem bernardi_sigma_grid_formula (F : Type) [Field F] [CharZero F] [Algebra F K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (loc : G →+ M) (log : K → K) (mulLog : ∀ a b, a ≠ 0 → b ≠ 0 → log (a*b) = log a + log b)
    (logExp : ∀ᶠ z : K in 𝓝 0, log (NormedSpace.exp z) = z)
    (x : G → ℚ) (h : G → K) (q : G →+ K)
    {W : WeierstrassCurve K} {R : PowerSeries K} (chart : SigmaFormalChart W R)
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (hh : BernardiNormalized (bernardiHeight log x (fun A => bernardiSum R (q A))) h)
    (hq : Tendsto q (comap loc (𝓝 0)) (𝓝 0))
    (nz : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 → q A ≠ 0)
    (b₂ : ℤ) (P : I → G)
    (nt : ∀ m : ℕ, 0 < m → ∀ i j, m • P i ≠ 0 ∧ m • (P i + P j) ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m → n ∣ m → ∀ (t : I → K) (j : PairIndex I),
      algebraMap F K ((m : F)^2) * bernardiGridHeight h P (pairIndexEquiv I j) =
        bernardiGridMark log x (fun A => bernardiSum (R+C ((b₂ : K)/12)) (q A)) q P m t j -
        t j.val.1 * (algebraMap F K (m : F) * q (P j.val.2)) -
        algebraMap F K ((b₂ : F)/12) * (algebraMap F K (m : F) * q (P j.val.1)) *
          (algebraMap F K (m : F) * q (P j.val.2)) := by
  let c := (b₂ : K)/12
  refine bernardi_grid_formula F loc log mulLog x _ h hh q b₂
    (fun A => bernardiSum (R+C c) (q A)) (fun A => NormedSpace.exp (c*q A^2/2)) ?_ P nt
  have tc : Tendsto (fun z : K => c*z^2/2) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : K => c*z^2/2) by fun_prop).tendsto 0
  filter_upwards [nz,hq.eventually (bernardi_shift_on_disc p chart h1 h3 c),
    hq.eventually (tc.eventually logExp)] with A hn he hl ha
  obtain ⟨hs,hu,hv⟩ := he (hn ha)
  refine ⟨hs,hu,hv,hl.trans ?_⟩
  unfold c
  ring

end
end Q484.Height

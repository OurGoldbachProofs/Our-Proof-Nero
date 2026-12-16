import Q484.Smooth.StationRecur

namespace Q484.Readout
open Q484.Smooth

private theorem station_exp_sum {d : ℕ} (x : Fin d → ℂ) :
    HasSum (fun k : Fin d → ℕ => ∏ j, x j ^ k j / ((k j).factorial : ℂ))
      (Complex.exp (∑ j, x j)) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have h0 : HasSum (fun m : ℕ => x 0 ^ m / (m.factorial : ℂ)) (Complex.exp (x 0)) := by
      simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (x 0)
    have h1 := ih fun i => x i.succ
    have hp := (summable_mul_of_summable_norm h0.summable.norm h1.summable.norm).hasSum
    rw [← tsum_mul_tsum_of_summable_norm h0.summable.norm h1.summable.norm,
      h0.tsum_eq, h1.tsum_eq, ← Complex.exp_add, ← Fin.sum_univ_succ] at hp
    apply (Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)).hasSum_iff.mp
    refine hp.congr_fun ?_
    rintro ⟨m, k⟩
    change (∏ j, x j ^ (Fin.cons m k : Fin (d+1) → ℕ) j /
      (((Fin.cons m k : Fin (d+1) → ℕ) j).factorial : ℂ)) = _
    simp [Fin.prod_univ_succ, div_mul_div_comm]

theorem stationSeries {T : Type*} {d : ℕ} (ψ : T → ℂ) (w : T → Fin d → ℂ)
    (t : T) (r : ℝ) (v : Fin d → ℂ) :
    HasSum (fun k => stationJetCoeff ψ w t k * (r : ℂ) ^ (∑ j, k j) * ∏ j, v j ^ k j)
      (ψ t * Complex.exp (∑ j, w t j * ((r : ℂ) * v j))) := by
  refine ((station_exp_sum (fun j => w t j * ((r : ℂ) * v j))).mul_left (ψ t)).congr_fun ?_
  intro k
  simp only [stationJetCoeff, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

end Q484.Readout



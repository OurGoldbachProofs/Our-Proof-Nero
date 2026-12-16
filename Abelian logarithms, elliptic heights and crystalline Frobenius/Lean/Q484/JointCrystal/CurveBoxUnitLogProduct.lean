import Q484.JointCrystal.CurveBoxUnitDivision

namespace Q484.JointCrystal
open Filter Topology NormedSpace Q484.Mixed
set_option maxHeartbeats 2000000

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] (p : ℕ) [hp : Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]

include alg in
theorem curveBoxExpMultiple {g : K} (hg : ‖g‖ₑ < (expSeries K K).radius) (n : ℕ) :
    n • g ∈ Metric.eball (0 : K) (expSeries K K).radius ∧
      exp g ^ n = exp (n • g) := by
  have hsmall : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap']
    exact Padic.norm_p_lt_one
  let y : expDisk hp.out hsmall := ⟨g,hg⟩
  let E := analyticDiskExp (expDisk hp.out hsmall) (expDisk_bound hp.out hsmall)
  refine ⟨disk_mem_exp_ball _ (expDisk_bound hp.out hsmall) (n • y),?_⟩
  have he := congrArg (fun z : Kˣ => (z : K)) (diskExp_pow E y n)
  rw [Units.val_pow_eq_pow_val] at he
  exact he

include alg in
theorem curveBoxExpNorm {g : K} (hg : ‖g‖ₑ < (expSeries K K).radius) :
    ‖exp g‖ = 1 := by
  obtain ⟨d,hd,h⟩ := curveBoxVectorDisk p (fun _ : Unit => g)
    (unit_disk exp exp_zero (padic_exp_continuousAt p K))
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hd.ne').mp
  rw [one_pow,← norm_pow,(curveBoxExpMultiple p hg d).2]
  exact h d (dvd_refl _) ()

theorem curveBoxUnitLogProduct {u g : K} (ha : IsIntegral ℚ_[p] u) (hu : ‖u‖ = 1)
    (hg : ‖g‖ₑ < (expSeries K K).radius) (he : IsIntegral ℚ_[p] (exp g)) :
    curveBoxUnitLog p (u * exp g) (ha.mul he)
      (by rw [norm_mul,hu,curveBoxExpNorm p hg,one_mul]) =
      curveBoxUnitLog p u ha hu + g := by
  have hW : Metric.eball (0 : K) (expSeries K K).radius ∈ 𝓝 (0 : K) :=
    Metric.eball_mem_nhds _ (padic_exp_radius_pos p K)
  obtain ⟨d,hd,h⟩ := curveBoxUnitLogDisk p (fun _ : Unit => u) (fun _ => ha)
    (fun _ => hu) (fun _ : Unit => (0 : K)) univ_mem hW
  have hprod : ‖u * exp g‖ = 1 := by rw [norm_mul,hu,curveBoxExpNorm p hg,one_mul]
  have H := curveBoxUnitDisk p (fun _ : Unit => u * exp g) (fun _ => ha.mul he)
    (fun _ => hprod) (fun _ : Unit => (0 : K)) univ_mem univ_mem
  have eq : H.exists.choose = (fun _ : Unit => curveBoxUnitLog p u ha hu + g) := by
    apply H.unique H.exists.choose_spec
    refine ⟨d,hd,?_⟩
    intro n hn
    refine ⟨fun _ => Set.mem_univ _,fun _ => ⟨Set.mem_univ _,?_⟩⟩
    obtain ⟨hu',eu⟩ := (h n hn).2 ()
    obtain ⟨hg',eg⟩ := curveBoxExpMultiple p hg n
    rw [mul_pow,eu,eg,nsmul_add,exp_add_of_mem_ball hu' hg']
  exact congrFun eq ()

end Q484.JointCrystal


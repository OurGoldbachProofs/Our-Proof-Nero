import Q484.JointCrystal.CurveBoxUnitDisk
import Q484.Mixed.DivisionDisk

namespace Q484.JointCrystal
open Filter Topology NormedSpace Q484.Mixed
set_option maxHeartbeats 2400000

theorem curveBoxUnitDivision {I J K V : Type} [Fintype I] [Fintype J]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    (u : J → Additive Kˣ) (ha : ∀ j, IsIntegral ℚ_[p] ((u j).toMul : K))
    (hu : ∀ j, ‖((u j).toMul : K)‖ = 1)
    (x : I → V) {U : Set V} (hU : U ∈ 𝓝 (0 : V)) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, d ∣ n →
      (∀ i, n • x i ∈ U) ∧ ∀ N : ℕ, ¬ p ∣ N →
        ∃ r : J → Additive Kˣ, ∀ j, N • r j = n • u j ∧
          ∀ a : ℕ, ((a • r j).toMul : K) =
            exp (((a:K)/(N:K)) * (n • curveBoxUnitLog p ((u j).toMul : K) (ha j) (hu j))) := by
  have hsmall : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hW : Metric.eball (0 : K) (expSeries K K).radius ∈ 𝓝 (0 : K) :=
    Metric.eball_mem_nhds _ (padic_exp_radius_pos p K)
  obtain ⟨d,hd,h⟩ := curveBoxUnitLogDisk p (fun j => ((u j).toMul : K)) ha hu x hU hW
  refine ⟨d,hd,?_⟩
  intro n hn
  obtain ⟨hv,hg⟩ := h n hn
  refine ⟨hv,?_⟩
  intro N hN
  let y : J → expDisk hp.out hsmall := fun j =>
    ⟨n • curveBoxUnitLog p ((u j).toMul : K) (ha j) (hu j), by
      rw [mem_expDisk]
      simpa only [Metric.mem_eball,edist_zero_right] using (hg j).1⟩
  let E := analyticDiskExp (expDisk hp.out hsmall) (expDisk_bound hp.out hsmall)
  refine ⟨fun j => E (expDiskDiv hp.out hsmall hN (y j)),?_⟩
  intro j
  constructor
  · rw [← map_nsmul,expDiskDiv_nsmul]
    apply Additive.toMul.injective
    apply Units.ext
    have he : (u j).toMul ^ n = (n • u j).toMul :=
      diskExp_pow (AddMonoidHom.id (Additive Kˣ)) (u j) n
    rw [← he,Units.val_pow_eq_pow_val]
    exact (hg j).2.symm
  · intro a
    rw [← map_nsmul]
    change exp (a • ((n • curveBoxUnitLog p ((u j).toMul : K) (ha j) (hu j)) / (N:K))) = _
    rw [nsmul_eq_mul, ← mul_div_assoc, div_mul_eq_mul_div]

end Q484.JointCrystal


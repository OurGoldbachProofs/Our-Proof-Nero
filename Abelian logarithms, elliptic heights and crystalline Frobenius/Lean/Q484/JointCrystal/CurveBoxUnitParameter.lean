import Q484.JointCrystal.CurveBoxUnitDivision

namespace Q484.JointCrystal
open Filter Topology NormedSpace
set_option maxHeartbeats 2200000

theorem curveBoxUnitParameter {J K V : Type} [Fintype J]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] (L : AddSubgroup V)
    (hL : (L : Set V) ∈ 𝓝 (0 : V)) (z : L) (u : J → Additive Kˣ)
    (ha : ∀ j, IsIntegral ℚ_[p] ((u j).toMul : K))
    (hu : ∀ j, ‖((u j).toMul : K)‖ = 1) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, d ∣ n → ∀ N : ℕ, ¬ p ∣ N →
      ∃ (l : L) (r : J → Additive Kˣ), N • l = n • z ∧ N • r = n • u ∧
        (∀ a : ℕ, ((a • l : L) : V) = ((a : ℚ_[p])/(N : ℚ_[p])) • (n • (z : V))) ∧
        ∀ j (a : ℕ), ((a • r j).toMul : K) = exp (((a : K)/(N : K)) *
          (n • curveBoxUnitLog p ((u j).toMul : K) (ha j) (hu j))) := by
  obtain ⟨ε,hε,inside⟩ := Metric.mem_nhds_iff.mp hL
  obtain ⟨d,hd,make⟩ := curveBoxUnitDivision p u ha hu (fun _ : Unit => (z : V))
    (Metric.ball_mem_nhds (0 : V) hε)
  refine ⟨d,hd,?_⟩
  intro n hn N hN
  obtain ⟨ball,div⟩ := make n hn
  obtain ⟨r,hr⟩ := div N hN
  have unit : ‖(N : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hN)
  have nz : (N : ℚ_[p]) ≠ 0 := fun e => zero_ne_one ((norm_zero : ‖(0 : ℚ_[p])‖ = 0).symm.trans
    ((congrArg norm e.symm).trans unit))
  have mem : (N : ℚ_[p])⁻¹ • (n • (z : V)) ∈ L := by
    apply inside
    rw [Metric.mem_ball,dist_zero_right,norm_smul,norm_inv,unit,inv_one,one_mul]
    simpa only [Metric.mem_ball,dist_zero_right] using ball ()
  refine ⟨⟨_,mem⟩,r,?_,funext (fun j => (hr j).1),?_,fun j => (hr j).2⟩
  · apply Subtype.ext
    change N • ((N : ℚ_[p])⁻¹ • (n • (z : V))) = n • (z : V)
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p] N,smul_inv_smul₀ nz]
  · intro a
    change a • ((N : ℚ_[p])⁻¹ • (n • (z : V))) = _
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p] a,smul_smul,div_eq_mul_inv]

end Q484.JointCrystal

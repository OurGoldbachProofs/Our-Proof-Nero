import Q484.JointCrystal.CurveBoxUnitDisk
import Q484.Height.BernardiLogValue
import Q484.Height.BernardiExpMap

namespace Q484.JointCrystal
open Filter Topology NormedSpace Q484.Mixed Q484.Height
set_option maxHeartbeats 2400000

theorem curveBoxBernardiLog (p : ℕ) [Fact p.Prime]
    (K : Type) [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    (f : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (hf : NormalizedLog p (RingHom.id ℚ_[p]) f)
    (x : ℚ_[p]) (hu : ‖algebraMap ℚ_[p] K x‖ = 1)
    (ha : IsIntegral ℚ_[p] (algebraMap ℚ_[p] K x)) :
    curveBoxUnitLog p (algebraMap ℚ_[p] K x) ha hu =
      algebraMap ℚ_[p] K (bernardiLogValue f x) := by
  have h : ‖x‖ = 1 := by rwa [norm_algebraMap'] at hu
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  have hi : IsIntegral ℚ_[p] x := isIntegral_algebraMap (R := ℚ_[p]) (A := ℚ_[p]) (x := x)
  have disk := curveBoxUnitDisk p (fun _ : Unit => algebraMap ℚ_[p] K x)
    (fun _ => ha) (fun _ => hu) (fun _ : Unit => (0 : K)) univ_mem univ_mem
  have spec : ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, d ∣ n →
      algebraMap ℚ_[p] K x ^ n = exp (n • algebraMap ℚ_[p] K (bernardiLogValue f x)) := by
    obtain ⟨d,hd,step⟩ := curveBoxUnitLogDisk p (fun _ : Unit => x)
      (fun _ => hi) (fun _ => h) (fun _ : Unit => (0 : ℚ_[p])) univ_mem
      (inter_mem (show {y | ∀ (u : ℚ_[p]ˣ) (m : ℤ), (u : ℚ_[p]) = (p : ℚ_[p])^m * exp y →
        f u = Multiplicative.ofAdd y} ∈ 𝓝 (0 : ℚ_[p]) from hf) (bernardi_exp_map p K))
    refine ⟨d,hd,?_⟩
    intro n hnd
    obtain ⟨⟨log,em⟩,pow⟩ := (step n hnd).2 ()
    have e := log ((Units.mk0 x hn)^n) 0 (by simpa using pow)
    rw [map_pow] at e
    have eq := congrArg Multiplicative.toAdd e
    rw [bernardiLogValue,dite_eq_right hn,← map_pow,pow,em,← map_nsmul]
    rw [toAdd_pow] at eq
    exact congrArg (fun z => exp (algebraMap ℚ_[p] K z)) eq.symm
  obtain ⟨d,hd,step⟩ := spec
  have eq : disk.exists.choose = fun _ : Unit => algebraMap ℚ_[p] K (bernardiLogValue f x) := by
    apply disk.unique disk.exists.choose_spec
    exact ⟨d,hd,fun n hnd => ⟨fun _ => Set.mem_univ _,fun _ =>
      ⟨Set.mem_univ _,step n hnd⟩⟩⟩
  exact congrFun eq ()

end Q484.JointCrystal



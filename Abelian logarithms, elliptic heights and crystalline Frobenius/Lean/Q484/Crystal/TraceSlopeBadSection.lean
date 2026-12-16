import Q484.Crystal.TraceSlopeBad
import Q484.Crystal.TraceSlopeOutside
import Q484.Crystal.TraceSlopeOrbit
import Q484.Crystal.TraceSlopeTelescope

namespace Q484.Crystal
set_option maxHeartbeats 1400000

theorem trace_slope_bad_section {K G : Type*} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup G] (N : ℕ) (positive : 0 < N) (unit : (N : K) ≠ 0)
    (card : Nat.card {P : G // N • P = 0} = N^2)
    (X b : G → K) (Cw : ℝ) (hCw : 0 ≤ Cw)
    (bound : ∀ P, N • P = 0 → P ≠ 0 → ‖X P‖ ≤ Cw / ‖(N : K)‖^2)
    (chord : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      P ≠ Q → P ≠ -Q → (b P + b Q - b (P+Q))^2 = X P + X Q + X (P+Q))
    (T : G) (hT : N • T = 0) (nz : T ≠ 0) :
    ‖b T‖ ≤ Real.sqrt Cw / ‖(N : K)‖^2 := by
  obtain ⟨R,hR,outside⟩ := trace_slope_outside card T hT nz positive
  let P := fun i : ℕ => R+i • T
  have tors (i : ℕ) : N • P i = 0 := by
    unfold P
    rw [nsmul_add,← mul_nsmul,Nat.mul_comm i N,mul_nsmul,hT,hR,nsmul_zero,add_zero]
  have succ (i : ℕ) : P (i+1) = P i + T := by
    unfold P
    rw [add_nsmul,one_nsmul,add_assoc]
  let s := fun i => b (P i) + b T - b (P (i+1))
  have sum : (N : K)*b T = ∑ i ∈ Finset.range N, s i := by
    apply trace_slope_telescope b R T N s hT
    intro i _
    exact (sub_sub_cancel (b (P i) + b T) (b (P (i+1)))).symm
  have hX (i : ℕ) : ‖X (P i)‖ ≤ Cw / ‖(N : K)‖^2 :=
    bound _ (tors i) (trace_slope_orbit_outside hT outside i).1
  apply trace_slope_bad_weight N (b T) s (fun i => X (P i)) (fun _ => X T)
    (fun i => X (P (i+1))) Cw hCw unit sum _ (fun i _ => hX i)
    (fun _ _ => bound T hT nz) (fun i _ => hX (i+1))
  intro i _
  obtain ⟨ne,ht,hn,_⟩ := trace_slope_orbit_outside hT outside i
  unfold s
  rw [succ i]
  exact chord _ T (tors i) hT ne nz ht hn

end Q484.Crystal



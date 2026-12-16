import Mathlib

namespace Q484.Crystal
variable {G K : Type*} [AddCommGroup G] [NormedField K] [IsUltrametricDist K]
    (z : G → K) (P : G)

theorem trace_slope_ball_iterate_good (Good : G → Prop) (hz : z 0 = 0)
    (hr : ‖z P‖ < 1) (h0 : Good 0)
    (step : ∀ Q, Good Q → ‖z Q‖ ≤ ‖z P‖ →
      Good (P+Q) ∧ ‖z (P+Q) - z P - z Q‖ ≤ ‖z P‖^5) (n : ℕ) :
    Good (n • P) ∧ ‖z (n • P)‖ ≤ ‖z P‖ ∧
      ‖z (n • P) - (n : K) * z P‖ ≤ ‖z P‖^5 := by
  have small : ‖z P‖^5 ≤ ‖z P‖ := pow_le_of_le_one (norm_nonneg _) hr.le (by decide)
  induction n with
  | zero =>
    rw [zero_smul,hz,Nat.cast_zero,zero_mul,sub_zero,norm_zero]
    exact ⟨h0,norm_nonneg _,pow_nonneg (norm_nonneg _) _⟩
  | succ n ih =>
    obtain ⟨good,err⟩ := step _ ih.1 ih.2.1
    rw [succ_nsmul,add_comm (n • P) P]
    refine ⟨good,?_,?_⟩
    · have sum := (IsUltrametricDist.norm_add_le_max (z P) (z (n • P))).trans
        (max_le le_rfl ih.2.1)
      have bound := (IsUltrametricDist.norm_add_le_max
        (z (P + n • P) - z P - z (n • P)) (z P + z (n • P))).trans
          (max_le (err.trans small) sum)
      rwa [sub_sub,sub_add_cancel] at bound
    · have bound := (IsUltrametricDist.norm_add_le_max
        (z (P + n • P) - z P - z (n • P)) (z (n • P) - (n : K) * z P)).trans
          (max_le err ih.2.2)
      rw [show z (P + n • P) - (↑(n+1 : ℕ) : K) * z P =
        (z (P + n • P) - z P - z (n • P)) + (z (n • P) - (n : K) * z P) by
          rw [Nat.cast_add,Nat.cast_one]; ring]
      exact bound

theorem trace_slope_ball_torsion_good (Good : G → Prop) (hz : z 0 = 0)
    (hr : ‖z P‖ < 1) (h0 : Good 0)
    (step : ∀ Q, Good Q → ‖z Q‖ ≤ ‖z P‖ →
      Good (P+Q) ∧ ‖z (P+Q) - z P - z Q‖ ≤ ‖z P‖^5)
    (N : ℕ) (hN : N • P = 0) (hpos : 0 < ‖z P‖) :
    ‖(N : K)‖ ≤ ‖z P‖^4 := by
  have h := (trace_slope_ball_iterate_good z P Good hz hr h0 step N).2.2
  rw [hN,hz,zero_sub,norm_neg,norm_mul,show ‖z P‖^5 = ‖z P‖^4 * ‖z P‖ from pow_succ _ 4] at h
  exact (mul_le_mul_iff_left₀ hpos).mp h

theorem trace_slope_ball_iterate (hz : z 0 = 0) (hr : ‖z P‖ < 1)
    (step : ∀ Q, ‖z Q‖ ≤ ‖z P‖ → ‖z (P+Q) - z P - z Q‖ ≤ ‖z P‖^5) (n : ℕ) :
    ‖z (n • P)‖ ≤ ‖z P‖ ∧ ‖z (n • P) - (n : K) * z P‖ ≤ ‖z P‖^5 :=
  (trace_slope_ball_iterate_good z P (fun _ => True) hz hr trivial
    (fun Q _ h => ⟨trivial,step Q h⟩) n).2

theorem trace_slope_ball_torsion (hz : z 0 = 0) (hr : ‖z P‖ < 1)
    (step : ∀ Q, ‖z Q‖ ≤ ‖z P‖ → ‖z (P+Q) - z P - z Q‖ ≤ ‖z P‖^5)
    (N : ℕ) (hN : N • P = 0) (hpos : 0 < ‖z P‖) :
    ‖(N : K)‖ ≤ ‖z P‖^4 :=
  trace_slope_ball_torsion_good z P (fun _ => True) hz hr trivial
    (fun Q _ h => ⟨trivial,step Q h⟩) N hN hpos

end Q484.Crystal

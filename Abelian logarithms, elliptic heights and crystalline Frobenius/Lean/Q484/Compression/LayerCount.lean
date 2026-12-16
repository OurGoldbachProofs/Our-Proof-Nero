import Mathlib

namespace Q484.Compression

private theorem layer_mono (p : ℕ) : Monotone (fun n : ℕ => n.choose p) := by
  apply monotone_nat_of_le_succ
  intro n
  cases p with
  | zero => simp
  | succ p =>
    change n.choose (p+1) ≤ (n+1).choose (p+1)
    rw [Nat.choose_succ_succ]
    exact Nat.le_add_left _ _

private theorem layer_step (n p : ℕ) (h : p ≤ n) :
    (n+1) * n.choose p = (p+1) * (n+1).choose (p+1) := by
  have a := Nat.choose_mul_factorial_mul_factorial h
  have b := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ h)
  rw [Nat.succ_sub_succ_eq_sub, Nat.factorial_succ p, Nat.factorial_succ n] at b
  apply Nat.eq_of_mul_eq_mul_right
    (show 0 < p.factorial * (n-p).factorial by positivity)
  calc
    _ = (n+1) * (n.choose p * p.factorial * (n-p).factorial) := by ring
    _ = (n+1) * n.factorial := by rw [a]
    _ = _ := by rw [← b]; ring

-- Lines 672–674, in cross-multiplied form for p positive proper variables.
theorem terminal_layer_ratio (J p w : ℕ) (hp : 0 < p) :
    J * ((J+p-1).choose p - (J-w+p-1).choose p) ≤
      p * w * (J+p-1).choose p := by
  cases p with
  | zero => omega
  | succ p =>
    rw [show J+p.succ-1 = J+p by omega, show J-w+p.succ-1 = J-w+p by omega]
    cases J with
    | zero => simp
    | succ j =>
      have hd : (j+1+p).choose (p+1) - (j+1-w+p).choose (p+1) ≤
          w * (j+p).choose p := by
        induction w with
        | zero => simp
        | succ w ih =>
          rw [Nat.succ_mul]
          by_cases hw : w ≤ j
          · have he : (j+1-w+p).choose (p+1) =
                (j-w+p).choose p + (j-w+p).choose (p+1) := by
              rw [show j+1-w+p = j-w+p+1 by omega, Nat.choose_succ_succ]
            have hm : (j-w+p).choose p ≤ (j+p).choose p :=
              layer_mono p (show j-w+p ≤ j+p by omega)
            rw [show j+1-w.succ = j-w by omega]
            omega
          · rw [show j+1-w.succ = j+1-w by omega]
            omega
      refine (Nat.mul_le_mul_left (j+1) hd).trans ?_
      calc
        _ ≤ (j+p+1) * (w * (j+p).choose p) := Nat.mul_le_mul_right _ (by omega)
        _ = w * ((j+p+1) * (j+p).choose p) := by ring
        _ = _ := by
          rw [layer_step (j+p) p (by omega), show j+1+p = j+p+1 by omega]
          ring

end Q484.Compression

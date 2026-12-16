import Q484.Arch.FourierTail
import Q484.Arch.JetOperator

namespace Q484.Arch

/- FW Lemma 4.2, p.23, the displayed Fourier decay and the equality
of the real and holomorphic jets on the interior. The phase factor
at a grid point is absorbed in c and has modulus one. -/
theorem fourier_jet_truncation {d L H J B q : ℕ} {A C : ℝ}
    (hl : 0 < L) (ha : 1 ≤ A) (hc : 0 ≤ C) (cut : 8 * C ≤ L)
    (cost : (2 : ℝ) ^ H * (A * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hb : B ≤ q) (hd : J + d < q)
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (c : (Fin d → ℤ) → ℂ) (z : (Fin d → ℤ) → Fin d → ℂ)
    (hz : ∀ u i, ‖z u i‖ ≤ A * (shellRadius u : ℝ))
    (hdec : ∀ u, 0 < shellRadius u →
      ‖c u‖ ≤ (2 : ℝ) ^ H * (C / (shellRadius u : ℝ)) ^ q)
    (a : (Fin d → ℕ) → ℂ)
    (hs : ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J →
      HasSum (fun u => c u * ∏ i, z u i ^ k i / ((k i).factorial : ℂ)) (a k)) :
    let b : (Fin d → ℕ) → ℂ := fun k => ∑ u ∈ retainedModes d L,
      c u * ∏ i, z u i ^ k i / ((k i).factorial : ℂ)
    let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S)
    ‖T (jetMulMatrix S a) - T (jetMulMatrix S b)‖ ≤
      S.card * (1 / 2 : ℝ) ^ q := by
  intro b T
  apply jetMul_opNorm_error S a b (by positivity)
  intro k hk j hjk
  have hj' : (∑ i, j i) ≤ J :=
    (Finset.sum_le_sum (fun i _ => hjk i)).trans (hj k hk)
  apply retained_error hl (zero_le_one.trans ha) hc cut cost hb hd _ (hs j hj')
  intro h u hu
  have hp : 0 < shellRadius u :=
    lt_of_le_of_lt (Nat.zero_le _) (mem_freqShell.mp hu).1
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (hdec u hp) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (shellJet_coeff hu ha _ (hz u) j hj') (by positivity)

end Q484.Arch

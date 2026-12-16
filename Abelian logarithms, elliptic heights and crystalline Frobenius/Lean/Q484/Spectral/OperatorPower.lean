import Q484.Spectral.OperatorRound
import Q484.Spectral.PowerPrecision

namespace Q484.Spectral
open scoped Matrix.Norms.Operator

variable {J Ω : Type*} [Fintype J] [Fintype Ω]

/-- A scalar contraction is a one-by-one matrix. -/
theorem scalar_op_error (A B : Matrix Unit Unit ℂ) :
    ‖A () () - B () ()‖ ≤ ‖A - B‖ := by
  change ‖(A - B) () ()‖ ≤ _
  simp [Matrix.linfty_opNorm_def]

theorem arrayNorm_of_uniform_error (T Z : J → ℂ) (δ : ℝ) (hd : 0 ≤ δ)
    (h : ∀ j, ‖T j - Z j‖ ≤ δ) :
    arrayNorm (T - Z) ≤ Real.sqrt (Fintype.card J) * δ := by
  calc
    _ ≤ Real.sqrt ((Fintype.card J : ℝ) * δ ^ 2) := by
      apply Real.sqrt_le_sqrt
      unfold arraySq
      simpa using (Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2))
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hd]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The bit precision is shared by all occurrences, including both endpoints.
The parameter P is the remaining precision after contracting one sample. -/
theorem opRound_weighted_power (A B : Ω → J → Matrix Unit κ ℂ)
    (s : Ω → J → List (Matrix κ κ ℂ × Matrix κ κ ℂ))
    (X Y : Ω → J → Matrix κ Unit ℂ) (T Z : Ω → J → ℂ) (c : Ω → ℂ)
    (t bits : ℕ) (M R P D L H : ℝ) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (ht : ∀ i, arrayNorm (T i) + 1 ≤ R)
    (hc : ∀ i, ‖c i‖ ≤ (2 : ℝ) ^ L)
    (hb : (Fintype.card Ω : ℝ) ≤ (2 : ℝ) ^ D)
    (hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ H)
    (hT : ∀ i j, T i j = (A i j * (((s i j).map Prod.fst).prod * X i j)) () ())
    (hZ : ∀ i j, Z i j = (B i j * (((s i j).map Prod.snd).prod * Y i j)) () ())
    (ha : ∀ i j, ‖A i j‖ ≤ M)
    (he : ∀ i j, ‖A i j - B i j‖ ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (hs : ∀ i j, ∀ p ∈ s i j, ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M ∧
      ‖p.1 - p.2‖ ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (hy : ∀ i j, ‖Y i j‖ ≤ M)
    (hx : ∀ i j, ‖X i j - Y i j‖ ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (δ : ℝ) (hd : 0 ≤ δ)
    (budget : ∀ i j, ((s i j).length + 2 : ℝ) * M ^ ((s i j).length + 1) *
      (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card J) * δ ≤ (2 : ℝ) ^ (-P)) :
    ‖∑ i, c i • (powerVector (T i) t - powerVector (Z i) t)‖ ≤
      (2 : ℝ) ^ (-P + D + L + H) := by
  refine weighted_power_error T Z c t R P D L H hp ht ?_ hc hb hh
  intro i
  refine (arrayNorm_of_uniform_error _ _ δ hd ?_).trans hδ
  intro j
  rw [hT, hZ]
  exact (scalar_op_error _ _).trans ((opRound_chain _ _ _ _ _ M _ hm (by positivity)
    (ha i j) (he i j) (hs i j) (hy i j) (hx i j)).trans (budget i j))

end Q484.Spectral

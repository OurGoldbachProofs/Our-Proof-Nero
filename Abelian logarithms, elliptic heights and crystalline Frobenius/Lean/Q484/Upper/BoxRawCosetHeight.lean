import Q484.Corners.BoxEntryBound
import Q484.Upper.BoxRawPhaseHeight
namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Readout Q484.Tensor Q484.Corners
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W Λ₀ W₀ : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem boxRawCosetHeight (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (l : Ξ) 
    (P U : ℝ) (hU : 0 ≤ U)
    (hx : ∀ s i w a, ‖(u.x l s i w a : ℂ)‖ ≤ U)
    (hc : ∀ w a p, (u.scalar w a p).re = 0)
    (hz : ∀ w a j, ‖gridLabelB full u.B₀ j (u.Δ w a j)‖ ≤ P)
    (hp : ∀ w a j, j ∈ fullᶜ → ‖u.proper w a j‖ ≤ P)
    (t R z : ℝ) (ht : 1 ≤ t) (hR : 12 ≤ R) (het : t = R^z)
    (hP : 0 ≤ P)
    (hn : (Fintype.card X : ℝ) ≤ 2^((m:ℝ)*t))
    (ha' : u.a₁ ≤ 2^((m:ℝ)*t)) (hb' : u.b₁ ≤ 2^((m:ℝ)*t))
    (hs : (Fintype.card σ:ℝ) ≤ 2^t) (hκ : (Fintype.card κ:ℝ) ≤ 2^t)
    (hu : U ≤ 2^t) (hp' : P ≤ 2^t)
    (hj : (J:ℝ) ≤ m*t) (hf : (full.card:ℝ) ≤ t)
    (hletters : ∀ f, u.letter l = .inl f → ∀ i j, ‖f i j‖ ≤ 2^((m:ℝ)*t)) :
    ∀ x y, ‖u.U₀ l x y‖ ≤ (2:ℝ)^((m:ℝ)*R^(2*z+1)) := by
  have hk : ((J + full.card * (m-1):ℕ):ℝ) ≤ 2*m*t := by
    have hle : ((m-1:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    rw [Nat.cast_add, Nat.cast_mul]
    nlinarith [mul_le_mul hf hle (Nat.cast_nonneg _) (by linarith : 0 ≤ t)]
  intro x y
  letI := u.finΛ
  letI := u.decΛ
  have hdim := Matrix.rank_mul_le_left u.R u.C
  rw [u.hrc, Matrix.rank_one] at hdim
  have hd := hdim.trans u.R.rank_le_card_width
  have hn' := (Nat.cast_le.mpr ((Fintype.card_congr
    (reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b)).le.trans hd)).trans hn
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card
    (((RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) from by
      have h := Matrix.rank_mul_le_left u.C u.R
      rw [u.hcr, Matrix.rank_one] at h
      exact (Fintype.card_pos_iff.mpr ⟨x⟩).trans_le (h.trans u.C.rank_le_card_width))
  have ha := (norm_nonneg _).trans (u.hc₁ x j)
  have hb := (norm_nonneg _).trans (u.hr₁ j y)
  refine (boxEntryBound u b l P U (2^((m:ℝ)*t)) hU (by positivity) hx hc hz hp hletters x y).trans ?_
  refine (boxRawPhaseHeight ht hU hP ha hb hn' ha' hb' hs hκ hu hp' hk).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hr : 0 < R := by linarith
  rw [show 2*z+1 = z+z+1 by ring, Real.rpow_add hr, Real.rpow_one, Real.rpow_add hr, ← het]
  nlinarith [mul_le_mul_of_nonneg_right hR (show 0 ≤ (m:ℝ)*t^2 by positivity)]

end Q484.Upper

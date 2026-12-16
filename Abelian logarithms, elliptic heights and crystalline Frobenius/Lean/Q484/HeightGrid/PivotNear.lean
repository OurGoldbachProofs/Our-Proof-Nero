import Q484.HeightGrid.StableNear
import Q484.Height.CoordinateGrid

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Main MvPolynomial
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 1800000 in
theorem pivot_near
    (r : ℕ) (fst snd : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) p ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z p)
    (L₀ : ℕ)
    (W : Submodule ℂ (MarkPower I J r))
    (stable : ∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix fst snd e n u c) x ∈ W)
    {B : Type} [Fintype B] [DecidableEq B]
    (T : MarkPower I J r →ₗ[ℂ] (B → ℂ)) (E : (B → ℂ) →ₗ[ℂ] MarkPower I J r)
    (A : Matrix B B ℂ) (R ε M δ : ℝ)
    (hW : ∀ x, T x = 0 → x ∈ W) (hTE : ∀ y, T (E y) = A.mulVec y)
    (hE : ∀ y, ‖E y‖ ≤ ‖y‖) (hA : 1 ≤ ‖A.det‖) (hR : 0 ≤ R)
    (hadj : ∀ i j, ‖A.adjugate i j‖ ≤ R)
    (hh : ‖T (pureCoordinates (2*r) (markNormalized fst snd e n U v z 0 0))‖ ≤ ε)
    (hM : 1 ≤ M) (small : M^3 * (Fintype.card B * (R * ε)) < 1)
    (prec : 6 * M^6 * (Fintype.card B * (R * ε)) ≤ δ)
    (hφ : ‖Φ‖ ≤ M) (hz : ‖markedSample r U (fun j => (a j : ℂ))‖ ≤ M)
    (hmain : 1 ≤ ‖Φ (markedSample r U (fun j => (a j : ℂ)))‖ / 2 * M)
    (hr : ∀ i : Option (MarkParam I J → Fin L₀), ‖aeval (projectMarks (fullPoint a i)) p / aeval (fun j => (a j : ℂ)) p‖ ≤ M)
    (A₀ V Z L C : ℝ) (hA₀ : 0 ≤ A₀) (hu : ∀ a b, ‖U a b‖ ≤ A₀)
    (hm : ∀ i : Option (MarkParam I J → Fin L₀), ∀ t, ‖projectMarks (fullPoint a i) t‖ ≤ L) (hv : ∀ i, ‖v i‖ ≤ V) (hZ : ∀ j, ‖z j‖ ≤ Z)
    (hC : 1 ≤ C) (he : ‖e‖ ≤ C) (hin : ‖1/n‖ ≤ C)
    (cu : (‖n‖*(2*A₀*L) + V)/(‖n‖*‖U.det‖) ≤ C)
    (cc : (‖n‖*L + Z + ‖e‖*(2*V*((‖n‖*(2*A₀*L) + V)/(‖n‖*‖U.det‖))))/‖U.det‖ ≤ C)
    (scale : (Fintype.card (Col I J) : ℝ)^(2*r) * (5*C^2)^(2*r) ≤ M)
    :
    W ⊓ LinearMap.ker Φ.toLinearMap < W ∧
    ∃ y : (MarkParam I J → Fin L₀) → MarkPower I J r, (∀ i, y i ∈ W) ∧
      (∀ i, Φ (y i) = 0) ∧ (∀ i, ‖gridTensor fst snd r U p a (some i) - y i‖ ≤ δ) := by
  let m := fun i : Option (MarkParam I J → Fin L₀) => projectMarks (fullPoint a i)
  let h := pureCoordinates (2*r) (markNormalized fst snd e n U v z 0 0)
  obtain ⟨w, hw, hw'⟩ := Q484.Stopping.pivot_correction W T E A h R ε
    hW hTE hE hA hR hadj hh
  let u := fun i => markSolveU n U v (m i)
  let c := fun i => markSolveC fst snd e n U v z (m i)
  let S := fun i => tensorAction (2*r) (markMatrix fst snd e n (u i) (c i))
  have orbit (i) : markedSample r U (m i) = S i h := by
    unfold S h markedSample
    rw [tensorAction_pure, markMatrix_apply fst snd e n U v z hn,
      (markNormalized_iff fst snd e n U v z hn hU (m i) (u i) (c i)).mpr ⟨rfl,rfl⟩]
  have bound (i) : ‖S i‖ ≤ M := by
    have bu (j) : ‖u i j‖ ≤ C :=
      (markSolveU_bound n U v (m i) hA₀ hu (hm i) hv j).trans cu
    have bc (j) : ‖c i j‖ ≤ C :=
      (markSolveC_bound fst snd e n U v z (m i) hA₀ hu (hm i) hv hZ j).trans cc
    refine (norm_tensorAction_le _ _ (5*C^2) (by positivity) ?_).trans scale
    exact markMatrix_bound fst snd e n (u i) (c i) hC he hin
      (fun j => (max_le_iff.mp (show max ‖(u i j).1‖ ‖(u i j).2‖ ≤ C by simpa only [Prod.norm_def] using bu j)).1) (fun j => (max_le_iff.mp (show max ‖(u i j).1‖ ‖(u i j).2‖ ≤ C by simpa only [Prod.norm_def] using bu j)).2) bc
  refine stable_marked_near fst snd r U p a ha L₀ W Φ read S
    (fun i => stable (u i) (c i)) h w hw δ orbit ?_ ?_
  · exact anchor_loss hM (norm_nonneg _) hmain (norm_nonneg _) hφ (bound none)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw' (by positivity)) small)
  have hm : 0 < M := by linarith
  have hs : M^3 * ‖h - w‖ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw' (by positivity)) small

  have pos := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hmain) hm.le
  have h1 : ‖h - w‖ ≤ 1 :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hM (n := 3))).trans hs.le
  intro i
  have h0 : projectMarks (fullPoint a (none : Option (MarkParam I J → Fin L₀))) =
      (fun j => (a j : ℂ)) := rfl
  simpa only [h0, norm_one, one_mul] using (precision_loss hM (norm_nonneg _) h1 pos hmain (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (bound i) (bound none) hz hφ (hr i) (show ‖(1 : ℂ)‖ ≤ M by simpa using hM)).trans
      ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans prec)

end Q484.HeightGrid


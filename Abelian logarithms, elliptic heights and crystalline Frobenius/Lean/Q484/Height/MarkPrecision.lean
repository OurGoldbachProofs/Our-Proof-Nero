import Q484.Height.OrbitGrid
import Q484.Main.Precision
import Q484.Stopping.PivotCorrection

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Criterion Q484.Main MvPolynomial
noncomputable section

variable {I J K : Type} [Field K] [CharZero K]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

/-- From a finite system of small residuals to a marked grid. -/
theorem grid_from_residuals
    (r : ℕ) (fst snd : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ) (fp : K)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (N : ℕ) (m : Option (Fin N) → MarkIndex I J → ℂ)
    (ha : m none = fun i => (a i : ℂ)) (d : Option (Fin N) → ℂ)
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
    (hφ : ‖Φ‖ ≤ M) (hz : ‖markedSample r U (m none)‖ ≤ M)
    (hmain : 1 ≤ ‖Φ (markedSample r U (m none))‖ / 2 * M)
    (hd : ∀ i, ‖d i‖ ≤ M)
    (hr : ∀ i, ‖aeval (m i) p / aeval (m none) p‖ ≤ M)
    (ht : ∀ i u c, markedSample r U (m i) =
      tensorAction (2*r) (markMatrix fst snd e n u c)
        (pureCoordinates (2*r) (markNormalized fst snd e n U v z 0 0)) →
      ‖tensorAction (2*r) (markMatrix fst snd e n u c)‖ ≤ M)
    (D : TraceData fp W Φ d (fun i => aeval (m i) p)
      (fun i => markedSample r U (m i)) none δ) :
    Nonempty (MarkedGrid U p fp a r Φ) := by
  let h := pureCoordinates (2*r) (markNormalized fst snd e n U v z 0 0)
  obtain ⟨w, hw, hw'⟩ := Q484.Stopping.pivot_correction W T E A h R ε
    hW hTE hE hA hR hadj hh
  refine grid_from_invariance r fst snd e n U v z hn hU p fp a Φ N m ha d W
    stable w hw δ ?_ D
  intro _ _ u c _ he
  have bound := fun i => ht i (u i) (c i) (he i)
  have hm : 0 < M := by linarith
  have hs : M^3 * ‖h - w‖ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw' (by positivity)) small
  refine ⟨anchor_loss hM (norm_nonneg _) hmain (norm_nonneg _) hφ (bound none) hs, ?_⟩
  have pos := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hmain) hm.le
  have h1 : ‖h - w‖ ≤ 1 :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hM (n := 3))).trans hs.le
  intro i
  exact (precision_loss hM (norm_nonneg _) h1 pos hmain (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (bound i) (bound none) hz hφ (hr i) (hd i)).trans
      ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans prec)

end
end Q484.Height

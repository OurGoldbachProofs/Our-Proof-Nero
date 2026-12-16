import Q484.FourierCut.ComplexDiff
import Q484.FourierCut.WordBound
import Q484.FourierCut.Jets

namespace Q484.FourierCut

open UnitAddTorus Q484.Arch

variable {d : ℕ}

noncomputable def axisFrequency (u : Fin d → ℤ) (i : Fin d) : ℂ :=
  phaseZ (Pi.single i 1) u

theorem norm_axisFrequency (u : Fin d → ℤ) (i : Fin d) :
    ‖axisFrequency u i‖ ≤ 2 * Real.pi * (shellRadius u : ℝ) := by
  refine (norm_phaseZ (Pi.single i 1) u).trans ?_
  have he : (∑ j, |(Pi.single i (1 : ℝ) : Fin d → ℝ) j|) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [he, mul_one]

theorem norm_complexSymbol {v : Fin d → Fin d → ℂ} {K : ℝ}
    (hv : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K)
    (u : Fin d → ℤ) (i : Fin d) :
    ‖complexSymbol v axisFrequency u i‖ ≤ K * (shellRadius u : ℝ) := by
  unfold complexSymbol
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hv i) (by positivity))
  rw [mul_assoc, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_axisFrequency u j) (norm_nonneg _)

theorem complex_torus_jet {L H J B q : ℕ} {K C : ℝ}
    (hl : 0 < L) (ha : 1 ≤ K) (hc : 0 ≤ C) (cut : 8 * C ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hb : B ≤ q) (hd : J + d < q)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : Continuous f)
    (v : Fin d → Fin d → ℂ) (hK : 2 * Real.pi ≤ K)
    (hv : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K)
    (hdec : ∀ u, 0 < shellRadius u →
      ‖mFourierCoeff f u‖ ≤ (2 : ℝ) ^ H * (C / (shellRadius u : ℝ)) ^ q)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) (x : Fin d → ℝ) :
    HasSum (fun u => mFourierCoeff f u * realPhase x u *
      ∏ i, complexSymbol v axisFrequency u i ^ k i / ((k i).factorial : ℂ))
      (complexMultiDeriv v k (realLift f) x / ∏ i, ((k i).factorial : ℂ)) := by
  let z := complexSymbol v axisFrequency
  have hz := norm_complexSymbol hv
  have haxis : ∀ (u : Fin d → ℤ) i, ‖axisFrequency u i‖ ≤ K * (shellRadius u : ℝ) := fun u i =>
    (norm_axisFrequency u i).trans (mul_le_mul_of_nonneg_right hK (by positivity))
  have hc0 : Summable (mFourierCoeff f) := by
    have h0 := fourierPower_summable hl ha hc cut cost hb hd (mFourierCoeff f)
      z hz hdec (fun _ => 0) (by simp)
    simp only [pow_zero, Finset.prod_const_one, mul_one] at h0
    exact h0.of_norm
  let g := fun u y => mFourierCoeff f u * realPhase y u
  have h0 : ∀ y, HasSum (fun u => g u y) (realLift f y) :=
    fun y => hasSum_series hf hc0 (fun i => (y i : UnitAddCircle))
  have hg : ∀ u y (i : Fin d) t, HasDerivAt (fun s : ℝ => g u (y + s • Pi.single i 1))
      (g u (y + t • Pi.single i 1) * axisFrequency u i) t := by
    intro u y i t
    simpa only [g, axisFrequency, mul_assoc] using
      (realPhase_hasDerivAt y (Pi.single i 1) u t).const_mul (mFourierCoeff f u)
  have h := (hasSum_complexMultiDeriv v g axisFrequency (realLift f) h0 hg
    (wordBound hl ha hc cut cost hb hd _ z hz hdec)
    (wordBound_mul hl ha hc cut cost hb hd _ z hz hdec _ haxis) k hk x).div_const
      (∏ i, ((k i).factorial : ℂ))
  simpa only [g, Finset.prod_div_distrib, mul_div_assoc] using h

end Q484.FourierCut


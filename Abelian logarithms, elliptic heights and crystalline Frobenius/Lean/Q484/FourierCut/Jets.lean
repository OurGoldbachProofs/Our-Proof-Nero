import Q484.FourierCut.Series
import Q484.FourierCut.Diff
import Q484.FourierCut.Summable
import Q484.FourierCut.Phase

namespace Q484.FourierCut

open UnitAddTorus Q484.Arch

noncomputable def realLift {d : ℕ} (f : UnitAddTorus (Fin d) → ℂ)
    (x : Fin d → ℝ) : ℂ := f (fun i => (x i : UnitAddCircle))

/-- At each real point the absolutely converging differentiated Fourier
series recovers the normalized directional jet. -/
theorem torus_jet {d L H J B q : ℕ} {K C : ℝ}
    (hl : 0 < L) (ha : 1 ≤ K) (hc : 0 ≤ C) (cut : 8 * C ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hb : B ≤ q) (hd : J + d < q)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : Continuous f)
    (v : Fin d → Fin d → ℝ)
    (hv : ∀ i, 2 * Real.pi * ∑ j, |v i j| ≤ K)
    (hdec : ∀ u, 0 < shellRadius u →
      ‖mFourierCoeff f u‖ ≤ (2 : ℝ) ^ H * (C / (shellRadius u : ℝ)) ^ q)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) (x : Fin d → ℝ) :
    HasSum (fun u => mFourierCoeff f u * realPhase x u *
      ∏ i, phaseZ (v i) u ^ k i / ((k i).factorial : ℂ))
      (multiDeriv v k (realLift f) x / ∏ i, ((k i).factorial : ℂ)) := by
  let z := fun (u : Fin d → ℤ) i => phaseZ (v i) u
  have hz : ∀ u i, ‖z u i‖ ≤ K * (shellRadius u : ℝ) := fun u i =>
    (norm_phaseZ (v i) u).trans (mul_le_mul_of_nonneg_right (hv i) (by positivity))
  have hs := fourierPower_summable hl ha hc cut cost hb hd (mFourierCoeff f) z hz hdec
  have hc0 : Summable (mFourierCoeff f) := by
    have h0 := hs (fun _ => 0) (by simp)
    simp only [pow_zero, Finset.prod_const_one, mul_one] at h0
    exact h0.of_norm
  let g := fun u y => mFourierCoeff f u * realPhase y u
  have h0 : ∀ y, HasSum (fun u => g u y) (realLift f y) :=
    fun y => hasSum_series hf hc0 (fun i => (y i : UnitAddCircle))
  have hg : ∀ u y i t, HasDerivAt (fun s : ℝ => g u (y + s • v i))
      (g u (y + t • v i) * z u i) t := by
    intro u y i t
    simpa only [g, z, mul_assoc] using
      (realPhase_hasDerivAt y (v i) u t).const_mul (mFourierCoeff f u)
  have hmaj : ∀ a : Fin d → ℕ, (∑ i, a i) ≤ J →
      ∃ b : (Fin d → ℤ) → ℝ, Summable b ∧
        ∀ u y, ‖g u y * ∏ i, z u i ^ a i‖ ≤ b u := by
    intro a h
    refine ⟨_, hs a h, ?_⟩
    intro u y
    simp only [g, norm_mul, norm_realPhase, mul_one, le_refl]
  have h := (hasSum_multiDeriv v g z (realLift f) h0 hg hmaj k hk x).div_const
    (∏ i, ((k i).factorial : ℂ))
  simpa only [g, z, Finset.prod_div_distrib, mul_div_assoc] using h

end Q484.FourierCut

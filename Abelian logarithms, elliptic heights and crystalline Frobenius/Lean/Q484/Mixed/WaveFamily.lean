import Q484.Mixed.WaveClosure
import Q484.Mixed.WaveCut

namespace Q484.Mixed
open MvPolynomial Q484.Local

theorem wave_family {K F L V G D S W : Type} [Field K] [Field F] [NormedField L]
    [Algebra K F] [Algebra K L] (σ : S → F →ₐ[K] L)
    (x : ∀ s, V → closureField (σ s)) (point : V → L)
    (hx : ∀ s, (closureField (σ s)).val ∘ x s = point)
    (raw : W → ℕ → Matrix (G × D) (G × D) (MvPolynomial V F))
    (π : S → Equiv.Perm (G × D)) (values : S → W → Matrix (G × D) (G × D) L)
    (m prec : ℝ) (extra : ℕ)
    (h : ∀ s u n, (∀ i j, i.1 ≠ j.1 → raw u n i j = 0) ∧
      (∀ i j, (π s i).1 ≠ (π s j).1 → values s u i j = 0) ∧
      ∀ i j, (raw u n i j).totalDegree ≤ n + extra ∧
        ‖(values s u - ((waveShear (π s) (raw u n)).map
          (MvPolynomial.map (σ s).toRingHom)).map (eval point)) i j‖ ≤
          (2:ℝ)^m * (1/2 : ℝ)^(n+1) ∧ ‖values s u i j‖ ≤ (2:ℝ)^m) :
    ∃ M : ∀ s, W → Matrix (G × D) (G × D) (closureField (σ s)),
      (∀ s u, (M s u).map (closureField (σ s)).val = values s u) ∧
      ∀ n : ℕ, ⌊m + 40 * prec⌋₊ ≤ n → ∀ s u i j,
        (raw u n i j).totalDegree ≤ n + extra ∧
        ‖(M s u - ((waveShear (π s) (raw u n)).map
          (MvPolynomial.map (closureFieldMap (σ s)).toRingHom)).map (eval (x s))) i j‖ ≤
          (2:ℝ)^(-40 * prec) ∧ ‖M s u i j‖ ≤ (2:ℝ)^m := by
  have he (s : S) (u : W) := wave_restrict (closureField (σ s)).toSubfield
    (show IsClosed (closureField (σ s) : Set L) from isClosed_closure)
    (closureFieldMap (σ s)).toRingHom (x s) (raw u) (π s) (values s u) ((2:ℝ)^m) extra
    (by
      have hh := h s u
      rw [← hx s] at hh
      exact hh)
  choose M hM hb using he
  refine ⟨M, hM, ?_⟩
  intro n hn s u i j
  obtain ⟨hd, herr, hsize⟩ := (hb s u n).2.2 i j
  exact ⟨hd, herr.trans (mixed_wave_cut_of_le m prec hn), hsize⟩

end Q484.Mixed

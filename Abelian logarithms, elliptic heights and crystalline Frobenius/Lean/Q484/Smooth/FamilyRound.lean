import Q484.Smooth.AllRound

namespace Q484.Smooth

open scoped NumberField

theorem gaussianDyadicRoundCorrections {K S I r : Type*} [Field K] [NumberField K]
    [Fintype I] [Fintype r] (σ : K →+* ℂ) (i : K) (hi : σ i = Complex.I)
    (bits : ℕ) (A : S → Matrix I r ℂ) (B : S → Matrix r I ℂ) {M N ε : ℝ}
    (ha : ∀ s j k, ‖A s j k‖ ≤ M) (hb : ∀ s k l, ‖B s k l‖ ≤ N)
    (he : (Fintype.card r : ℝ) * (M * (2 / (2 : ℝ)^bits) +
      (2 / (2 : ℝ)^bits) * (N + 2 / (2 : ℝ)^bits)) ≤ ε) :
    ∃ C : S → Matrix I I K, ∀ s,
      (∀ τ : K →+* ℂ, ((C s).map τ).rank ≤ Fintype.card r) ∧
      (∀ j k, ‖σ (C s j k) - (A s * B s) j k‖ ≤ ε) ∧
      (∀ j k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) ^ 2) (C s j k)) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (C s j k)‖ ≤ (Fintype.card r : ℝ) *
        (M + 2 / (2 : ℝ)^bits) * (N + 2 / (2 : ℝ)^bits)) := by
  choose L R D h using fun s =>
    gaussianDyadicRoundMatrixAll σ i hi bits (A s) (B s) (ha s) (hb s)
  refine ⟨fun s => L s * R s, ?_⟩
  intro s
  obtain ⟨hD, _, _, hL, hR, hr, herr, hprod⟩ := h s
  refine ⟨hr, ?_, ?_, hprod⟩
  · intro j k
    rw [norm_sub_rev]
    exact (herr j k).trans he
  · intro j k
    rw [← hD, pow_two]
    change IdealClears (D s * D s) ((L s * R s) j k)
    rw [Matrix.mul_apply]
    exact IdealClears.sum fun l _ => (hL j l).1.mul (hR l k).1

end Q484.Smooth



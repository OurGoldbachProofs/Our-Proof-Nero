import Q484.Upper.StreamBounds
import Q484.JointCrystal.CurveModelOrbit

namespace Q484.JointCrystal
open Q484.Smooth MvPolynomial
open scoped NumberField
noncomputable section

variable {K F X T Ξ J : Type} [Field K] [NumberField K] [Field F] [Algebra F K]

theorem curveModelRatio (D : Ideal (𝓞 K)) (p q : K) (B : ℝ) (hb : 0 ≤ B)
    (h : ∃ a b : 𝓞 K, D ≤ Ideal.span {b} ∧
      p / q = algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b ∧
      ∀ σ : K →+* ℂ, ‖σ (algebraMap (𝓞 K) K a)‖ ≤ B * ‖σ (algebraMap (𝓞 K) K b)‖) :
    IdealClears D (p / q) ∧ ∀ σ : K →+* ℂ, ‖σ (p / q)‖ ≤ B := by
  obtain ⟨a,b,hs,he,ha⟩ := h
  rw [he]
  by_cases hz : algebraMap (𝓞 K) K b = 0
  · rw [hz, div_zero]
    exact ⟨fun r _ => ⟨0, by simp⟩, fun σ => by simpa using hb⟩
  constructor
  · intro r hr
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp (hs hr)
    refine ⟨c * a, ?_⟩
    rw [map_mul, map_mul]
    field_simp
  · intro σ
    rw [map_div₀, norm_div]
    have hσ : σ (algebraMap (𝓞 K) K b) ≠ 0 := by
      rw [← map_zero σ]
      exact σ.injective.ne hz
    exact (div_le_iff₀ (norm_pos_iff.mpr hσ)).mpr (ha σ)

theorem curveModelDigitBounds [Fintype X] [DecidableEq X]
    (window : T → ℤ → Prop) (digits : T → ℤ → List Ξ)
    (num den : Ξ → X → X → MvPolynomial J F) (v : Ξ → J → K)
    (D : Ideal (𝓞 K)) (hD : D ≠ ⊥) (n : ℕ) (B W : ℝ) (hb : 0 ≤ B)
    (hn : (n : ℝ) * normalizedLogNorm D ≤ W * Real.log 2)
    (hl : ∀ t u, window t u → (digits t u).length ≤ n)
    (h : ∀ t u, window t u → ∀ l ∈ digits t u, ∀ i j,
      ∃ a b : 𝓞 K, D ≤ Ideal.span {b} ∧
        aeval (v l) (num l i j) / aeval (v l) (den l i j) =
          algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b ∧
        ∀ σ : K →+* ℂ, ‖σ (algebraMap (𝓞 K) K a)‖ ≤ B * ‖σ (algebraMap (𝓞 K) K b)‖) :
    let Z := fun l => curveModelLetters (num l) (den l) (v l)
    let B₀ := ((Fintype.card X : ℝ) * B + 1)^n
    D^n ≠ ⊥ ∧ normalizedLogNorm (D^n) ≤ W * Real.log 2 ∧ 1 ≤ B₀ ∧
    (∀ t u, window t u → ∀ i j, IdealClears (D^n) (((digits t u).map Z).prod i j)) ∧
    ∀ t u, window t u → ∀ (σ : K →+* ℂ) i j, ‖σ (((digits t u).map Z).prod i j)‖ ≤ B₀ := by
  intro Z B₀
  have ratio := fun t u (hw : window t u) l (hm : l ∈ digits t u) i j =>
    curveModelRatio D (aeval (v l) (num l i j)) (aeval (v l) (den l i j)) B hb
      (h t u hw l hm i j)
  have both := gridDigitBound window digits Z hl
    (J := D) (fun t u hw l hm i j => (ratio t u hw l hm i j).1) hb
    (fun t u hw l hm σ i j => (ratio t u hw l hm i j).2 σ)
  refine ⟨pow_ne_zero n hD, ?_, one_le_pow₀ (le_add_of_nonneg_left (by positivity)),
    fun t u hw => (both t u hw).1, fun t u hw => (both t u hw).2⟩
  unfold normalizedLogNorm
  rw [map_pow, Nat.cast_pow, Real.log_pow, mul_div_assoc]
  exact hn

end
end Q484.JointCrystal

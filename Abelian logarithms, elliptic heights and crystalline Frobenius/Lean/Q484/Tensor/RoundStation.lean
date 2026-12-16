import Q484.Tensor.RoundedWords

namespace Q484.Tensor
open Q484.Smooth
open scoped NumberField

variable {F Z I J W U : Type*} [Field F] [NumberField F]
  [Fintype I] [DecidableEq I] [Fintype J]

/-- Joint rounding of scalar weights and both correction factors.
The word operators are held fixed at the distinguished embedding. -/
theorem roundStation (σ : F →+* ℂ) (ii : F) (hi : σ ii = Complex.I)
    (bits : ℕ) (s : Z → Finset W) (w : Z → W → ℂ)
    (L : Z → Matrix I J ℂ) (R : Z → Matrix J I ℂ)
    {M N : ℝ} (hl : ∀ z i j, ‖L z i j‖ ≤ M) (hr : ∀ z i j, ‖R z i j‖ ≤ N) :
    let D := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}
    let e := 2 / (2 : ℝ)^bits
    ∃ (v : Z → W → F) (A : Z → Matrix I J F) (B : Z → Matrix J I F),
      (∀ z k, k ∈ s z → IdealClears D (v z k)) ∧
      (∀ z i j, IdealClears D (A z i j)) ∧
      (∀ z i j, IdealClears D (B z i j)) ∧
      (∀ z k, ‖w z k - σ (v z k)‖ ≤ e) ∧
      (∀ z i j, ‖L z i j - σ (A z i j)‖ ≤ e) ∧
      (∀ z i j, ‖R z i j - σ (B z i j)‖ ≤ e) ∧
      (∀ z (τ : F →+* ℂ), ((A z * B z).map τ).rank ≤ Fintype.card J) ∧
      (∀ z (letters : W → List U) (T : U → Matrix I I F) (E : W → Matrix I I F) i j,
        ‖weightedWords (s z) (w z) (L z * R z) letters
          (fun u => (T u).map σ) (fun k => (E k).map σ) i j -
          σ (weightedWords (s z) (v z) (A z * B z) letters T E i j)‖ ≤
          Fintype.card J * (M * e + e * (N + e)) +
          ∑ k ∈ s z, e * ‖(((letters k).map (fun u => (T u).map σ)).prod *
            (E k).map σ) i j‖) := by
  classical
  intro D e
  obtain ⟨v, _, rfl, _, _, hv⟩ := gaussianDyadicRoundIdeal σ ii hi bits
    (fun p : Z × W => w p.1 p.2)
  choose A B d h using fun z => gaussianDyadicRoundMatrix σ ii hi bits (L z) (R z)
    (hl z) (hr z)
  have hd (z : Z) : d z = D := (h z).1
  have hA z := (h z).2.2.2.1
  have hB z := (h z).2.2.2.2.1
  refine ⟨fun z k => v (z,k), A, B, fun z k _ => (hv (z,k)).1,
    fun z i j => hd z ▸ (hA z i j).1, fun z i j => hd z ▸ (hB z i j).1,
    fun z k => (hv (z,k)).2, fun z i j => (hA z i j).2, fun z i j => (hB z i j).2,
    fun z => (h z).2.2.2.2.2.1, ?_⟩
  intro z letters T E i j
  have hm := congrArg (fun X : Matrix I I ℂ => X i j)
    (weightedWords_map σ (s z) (fun k => v (z,k)) (A z * B z) letters T E)
  simp only [Matrix.map_apply] at hm
  rw [hm]
  simp only [weightedWords, Matrix.of_apply, Matrix.map_apply, add_sub_add_comm,
    ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add ((h z).2.2.2.2.2.2 i j)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)))
  intro k _
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hv (z,k)).2 (norm_nonneg _)

end Q484.Tensor

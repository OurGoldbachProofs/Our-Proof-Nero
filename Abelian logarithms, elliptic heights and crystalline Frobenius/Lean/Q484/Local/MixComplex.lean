import Q484.PositiveSection.LetterMixWords

namespace Q484.PositiveSection
open Q484.Smooth Q484.Compression
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000 in
theorem mixComplex (Λ T : Type) [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]
    {R G K S F : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
    [Field K] {d J : ℕ}
    (Z : S → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (U : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (A : F → Matrix (Λ × ((T × (R → G)) × (R → JetIndex d J)))
      (Λ × ((T × (R → G)) × (R → JetIndex d J))) K)
    {w : ℝ} (hw : 0 ≤ w)
    (hcase : ∀ f, (∃ pick : R → S, A f = globalBlocks
      (fun _ : Λ => globalShiftJointField T (fun b => Z (pick b)))) ∨
      (∀ (σ : K →+* ℂ) i j, ‖σ (A f i j)‖ ≤ (2:ℝ)^w))
    (hx : (Fintype.card (Λ × ((T × (R → G)) × (R → JetIndex d J))) : ℝ) ≤ (2:ℝ)^w)
    (hall : ∀ (σ : K →+* ℂ) (i : Option S) j k,
      ‖σ ((Option.elim i 1 Z * U) j k)‖ ≤ (2:ℝ)^w)
    (f : F) (σ : K →+* ℂ) (p q : Λ × ((T × (R → G)) × (R → JetIndex d J))) :
    ‖σ ((A f * globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))) p q)‖ ≤
      (2:ℝ)^w * (2:ℝ)^w * ((2:ℝ)^w)^Fintype.card R := by
  have hd (i : Option S) (j k : JetIndex d J × G) :
      IdealClears (⊤ : Ideal K) ((Option.elim i 1 Z * U) j k) :=
    fun a _ => ⟨a * ((Option.elim i 1 Z * U) j k), rfl⟩
  have hp : 1 ≤ (2:ℝ)^w := Real.one_le_rpow (by norm_num) hw
  have hs := zero_le_one.trans hp
  rcases hcase f with ⟨pick,hpick⟩ | ha
  · rw [hpick]
    have hm := letterTensorMulEntries Λ T (fun b => Z (pick b)) U
      (fun b => hd (some (pick b))) (fun b τ => hall τ (some (pick b))) hs
    exact ((hm p q).2 σ).trans
      (le_mul_of_one_le_left (pow_nonneg hs _) (one_le_mul_of_one_le_of_one_le hp hp))
  · have hc := letterTensorMulEntries Λ T
      (fun _ : R => (1 : Matrix (JetIndex d J × G) (JetIndex d J × G) K)) U
      (fun _ => hd none) (fun _ τ => hall τ none) hs
    rw [letterTensorOne, one_mul] at hc
    exact letterMixEntries hs (pow_nonneg hs _) hx ha (fun τ i j => (hc i j).2 τ) σ p q

end Q484.PositiveSection

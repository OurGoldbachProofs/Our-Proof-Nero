import Q484.PositiveSection.LetterTensorWords
import Q484.PositiveSection.LetterTensorRank
import Q484.PositiveSection.LetterTensorRankBudget

import Q484.PositiveSection.LetterMixEntries
import Q484.PositiveSection.LetterMixDen
import Q484.PositiveSection.LetterMixBudget
import Q484.PositiveSection.LetterTensorOne
namespace Q484.PositiveSection
open Q484.Scales Q484.Smooth Q484.MovingCompare Q484.Compression Filter
open scoped NumberField

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5200000 in
theorem letterMixWords {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (a c : ℕ) :
    ∀ᶠ i in atTop, let r := smoothR (m i)
    let w := (m i:ℝ)*r^(a:ℝ)
    let W := (m i:ℝ)*r^((a+5:ℕ):ℝ)
    ∀ (Λ T : Type) [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]
      {R G K S F : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
      [Field K] [NumberField K] [Fintype S] {d J : ℕ}
      (Z : S → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
      (U : Matrix (JetIndex d J × G) (JetIndex d J × G) K) (A : F → Matrix
        (Λ × ((T × (R → G)) × (R → JetIndex d J))) (Λ × ((T × (R → G)) × (R → JetIndex d J))) K)
      (D' : Ideal (𝓞 K)), D' ≠ ⊥ → normalizedLogNorm D' ≤ w * Real.log 2 →
      (∀ f, (∃ pick : R → S, A f = globalBlocks (fun _ : Λ => globalShiftJointField T (fun b => Z (pick b)))) ∨
        ((∀ i j, IdealClears D' (A f i j)) ∧ (∀ (σ : K →+* ℂ) i j, ‖σ (A f i j)‖ ≤ (2:ℝ)^w))) →
      1 ≤ Fintype.card (JetIndex d J × G) →
      Fintype.card R ≤ ⌈r⌉₊^2 →
      (Fintype.card (Λ × ((T × (R → G)) × (R → JetIndex d J))) : ℝ) ≤ (2:ℝ)^w →
      ((1-U).rank:ℝ)*r^31 ≤ Fintype.card (JetIndex d J × G) * (2*(c:ℝ)) →
      (∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List (Option S)),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n) (l := l) x (fun s => Option.elim s 1 Z * U) digits w ((2:ℝ)^w))) →
      let C := globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))
      ((1-C).rank:ℝ)*r^29 ≤ Fintype.card (Λ × ((T × (R → G)) × (R → JetIndex d J))) * (8*(c:ℝ)) ∧
      ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List F),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n) (l := l) x (fun f => A f * C) digits W ((2:ℝ)^W)) := by
  filter_upwards [letterMixBudget scale k a, letterMixBudgetLog scale k a,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hb hl hr
  intro r w W Λ T _ _ _ _ R G K S F _ _ _ _ _ _ _ d J Z U A D' hD hlogD hcase hd ht hx hU hw C
  refine ⟨?_,?_⟩
  · rw [letterTensorCard]
    exact letterTensorRankBudget hr ht hd hU (letterTensorRank Λ T R U)
  intro n l x digits hlen
  obtain ⟨I,size,hI,hs,hden,hall,hsize,hlog⟩ :=
    letterTensorUniform (fun s : Option S => Option.elim s 1 Z * U) hk hw
  have hc := letterTensorMulEntries Λ T (fun _ : R => (1 : Matrix (JetIndex d J × G) (JetIndex d J × G) K)) U
    (fun _ => hden none) (fun _ => hall none) hs
  rw [letterTensorOne, one_mul] at hc
  have hw₀ : 0 ≤ w := by
    have : 1 ≤ r := hr
    unfold w
    positivity
  have hp : 1 ≤ (2:ℝ)^w := Real.one_le_rpow (by norm_num) hw₀
  have he (f : F) :
      (∀ p q, IdealClears (D' * I^Fintype.card R) ((A f * C) p q)) ∧
      (∀ (σ : K →+* ℂ) p q, ‖σ ((A f * C) p q)‖ ≤ (2:ℝ)^w * (2:ℝ)^w * size^Fintype.card R) := by
    rcases hcase f with ⟨pick,hpick⟩ | ⟨ha,ha'⟩
    · rw [hpick]
      have hm := letterTensorMulEntries Λ T (fun b => Z (pick b)) U
        (fun b => hden (some (pick b))) (fun b => hall (some (pick b))) hs
      refine ⟨letterMixDenRight D' (fun p q => (hm p q).1), fun σ p q => ?_⟩
      exact ((hm p q).2 σ).trans (le_mul_of_one_le_left (pow_nonneg hs _) (one_le_mul_of_one_le_of_one_le hp hp))
    · exact ⟨letterMixDen ha (fun p q => (hc p q).1), letterMixEntries (by positivity)
        (pow_nonneg hs _) hx ha' (fun σ p q => (hc p q).2 σ)⟩
  refine ⟨⟨D' * I^Fintype.card R,mul_ne_zero hD (pow_ne_zero _ hI), k*(3*2^k),
    (2:ℝ)^w * (2:ℝ)^w * size^Fintype.card R,by positivity, fun t y _ => hlen t y,
    fun _ _ _ f _ => (he f).1,fun _ _ _ f _ => (he f).2,?_,?_⟩⟩
  · have hdim : (1:ℝ) ≤ Fintype.card (JetIndex d J × G) := by exact_mod_cast hd
    have hs' : (1*size+1)^(k*(3*2^k)) ≤ (2:ℝ)^w := by
      refine le_trans ?_ hsize
      gcongr
    rw [← mul_assoc]
    have hh := hb 1 size ((Fintype.card (Λ × ((T × (R → G)) × (R → JetIndex d J))) : ℝ) *
      ((2:ℝ)^w * (2:ℝ)^w)) _ le_rfl hs (by positivity) hs' ht
    simp only [one_pow,mul_one] at hh
    apply hh
    rw [show 3*w = w+(w+w) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),
        Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  · rw [letterMixDenNorm hD (pow_ne_zero _ hI), letterTensorDenNorm]
    exact hl _ ht _ _ hlog hlogD

end Q484.PositiveSection


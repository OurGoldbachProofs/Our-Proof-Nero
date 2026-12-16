import Q484.PositiveSection.LetterTensorWords
import Q484.PositiveSection.LetterTensorRank
import Q484.PositiveSection.LetterTensorRankBudget

namespace Q484.PositiveSection
open Q484.Scales Q484.Smooth Q484.MovingCompare Q484.Compression Filter
open scoped NumberField

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2800000 in
theorem letterTensorLift {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (a c : ℕ) :
    ∀ᶠ i in atTop, let r := smoothR (m i)
    let w := (m i:ℝ)*r^(a:ℝ)
    let W := (m i:ℝ)*r^((a+5:ℕ):ℝ)
    ∀ (Λ T : Type) [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]
      {R G K S F : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
      [Field K] [NumberField K] [Fintype S] [Nonempty S] {d J : ℕ}
      (Z : S → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
      (U : Matrix (JetIndex d J × G) (JetIndex d J × G) K) (pick : F → R → S),
      1 ≤ Fintype.card (JetIndex d J × G) →
      Fintype.card R ≤ ⌈r⌉₊^2 →
      ((Fintype.card Λ * Fintype.card T : ℕ):ℝ) ≤ (2:ℝ)^w →
      ((1-U).rank:ℝ)*r^31 ≤ Fintype.card (JetIndex d J × G) * (2*(c:ℝ)) →
      (∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List S),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n) (l := l) x (fun s => Z s * U) digits w ((2:ℝ)^w))) →
      let A := fun f => globalBlocks (fun _ : Λ => globalShiftJointField T (fun b => Z (pick f b)))
      let C := globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))
      ((1-C).rank:ℝ)*r^29 ≤ Fintype.card (Λ × ((T × (R → G)) × (R → JetIndex d J))) * (8*(c:ℝ)) ∧
      ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List F),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n) (l := l) x (fun f => A f * C) digits W ((2:ℝ)^W)) := by
  filter_upwards [letterTensorWords scale hk a, (smooth_top.comp scale.m_top).eventually
    (eventually_ge_atTop 1)] with i hh hr
  intro r w W Λ T _ _ _ _ R G K S F _ _ _ _ _ _ _ _ d J Z U pick hd ht hq hU hw A C
  refine ⟨?_,hh Λ T Z U pick hd ht hq hw⟩
  rw [letterTensorCard]
  exact letterTensorRankBudget hr ht hd hU (letterTensorRank Λ T R U)

end Q484.PositiveSection

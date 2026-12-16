import Q484.PositiveSection.LetterTensorUniform
import Q484.PositiveSection.LetterTensorBudget
import Q484.PositiveSection.LetterTensorEntries

namespace Q484.PositiveSection
open Q484.Scales Q484.Smooth Q484.MovingCompare Q484.Compression Filter
open scoped Classical NumberField

theorem letterTensorCard (Λ T R G : Type) [Fintype Λ] [Fintype T] [Fintype R]
    [DecidableEq R] [Fintype G] (d J : ℕ) :
    Fintype.card (Λ × ((T × (R → G)) × (R → JetIndex d J))) =
      Fintype.card Λ * Fintype.card T * Fintype.card (JetIndex d J × G)^Fintype.card R := by
  simp only [Fintype.card_prod,Fintype.card_fun,mul_pow]
  ring

set_option maxHeartbeats 2800000 in
theorem letterTensorWords {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (a : ℕ) :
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
      (∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List S),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n) (l := l) x (fun s => Z s * U) digits w ((2:ℝ)^w))) →
      let A := fun f => globalBlocks (fun _ : Λ => globalShiftJointField T (fun b => Z (pick f b)))
      let C := globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))
      ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List F),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n) (l := l) x (fun f => A f * C) digits W ((2:ℝ)^W)) := by
  filter_upwards [letterTensorBudget scale k a, letterTensorBudgetLog scale a] with i hb hl
  intro r w W Λ T _ _ _ _ R G K S F _ _ _ _ _ _ _ _ d J Z U pick hd ht hq hw A C n l x digits hlen
  obtain ⟨I,size,hI,hs,hden,hall,hsize,hlog⟩ := letterTensorUniform (fun s => Z s * U) hk hw
  have he (f : F) := letterTensorMulEntries Λ T (fun b => Z (pick f b)) U
    (fun b => hden (pick f b)) (fun b => hall (pick f b)) hs
  refine ⟨⟨I^Fintype.card R,?_, k*(3*2^k),size^Fintype.card R,pow_nonneg hs _,
    fun t y _ => hlen t y,?_,?_,?_,?_⟩⟩
  · exact pow_ne_zero _ hI
  · exact fun _ _ _ f _ p q => (he f p q).1
  · exact fun _ _ _ f _ σ p q => (he f p q).2 σ
  · rw [letterTensorCard, Nat.cast_mul, Nat.cast_pow]
    exact hb _ _ _ _ (by exact_mod_cast hd) hs (by positivity) hsize ht hq
  · rw [letterTensorDenNorm]
    exact hl _ ht _ _ hlog

end Q484.PositiveSection

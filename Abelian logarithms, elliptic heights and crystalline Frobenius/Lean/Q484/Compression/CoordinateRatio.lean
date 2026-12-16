import Q484.Compression.CoordinateCost

noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

theorem fee_direction {n₀ : ℕ} (n d : Fin n₀ → ℕ) (r L C : ℕ)
    (hn : ∀ i, 0 < n i) (hr : L ≤ r) (hs : ∀ i, L * d i ≤ n i) :
    L * (C + r * ∑ i, d i * C / n i) ≤ (1 + n₀) * (r * C) := by
  have each (i : Fin n₀) : L * (d i * C / n i) ≤ C := by
    apply Nat.le_of_mul_le_mul_right _ (hn i)
    rw [Nat.mul_assoc]
    refine (Nat.mul_le_mul_left L (Nat.div_mul_le_self _ _)).trans ?_
    rw [← Nat.mul_assoc, Nat.mul_comm C]
    exact Nat.mul_le_mul_right C (hs i)
  have total : L * (∑ i, d i * C / n i) ≤ n₀ * C := by
    rw [Finset.mul_sum]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => each i)
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_left_comm L r, Nat.mul_left_comm n₀ r]
  exact Nat.add_le_add (Nat.mul_le_mul_right C hr) (Nat.mul_le_mul_left r total)

theorem fee_slots {α : Type} [Fintype α] [DecidableEq α]
    (b : α → ℕ) (size R Y : ℕ)
    (hb : ∀ j, 2 * R^3 * Fintype.card α * b j ≤ size) :
    2 * ((∑ j, b j * ∏ _t ∈ Finset.univ.erase j, size) * Y) * R^3 ≤
      size ^ Fintype.card α * Y := by
  cases isEmpty_or_nonempty α with
  | inl h => simp
  | inr h =>
    have each (j : α) :
        Fintype.card α * (2 * R^3 * (b j * ∏ _t ∈ Finset.univ.erase j, size)) ≤
          size ^ Fintype.card α := by
      calc
        _ = 2 * R^3 * Fintype.card α * b j * ∏ _t ∈ Finset.univ.erase j, size := by ring
        _ ≤ size * ∏ _t ∈ Finset.univ.erase j, size := Nat.mul_le_mul_right _ (hb j)
        _ = _ := by
          rw [Finset.mul_prod_erase Finset.univ (fun _ : α => size) (Finset.mem_univ j)]
          simp
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => each j
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have hle := Nat.le_of_mul_le_mul_left hsum (Fintype.card_pos (α := α))
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right Y hle)
    ring

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}

theorem coordinateFee_ratio (D κ W : Type) (k m J d₀ N : ℕ) (full : Finset σ)
    (q : Fin n₀ → ℕ) [Fintype D] [Fintype κ] [Fintype W]
    [∀ i, NeZero (N * q i)] (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ) (R L : ℕ)
    (hL : 2 * R^3 * full.card * (1 + n₀) ≤ L)
    (hr : L ≤ tileRows d₀ (∏ i, q i))
    (hs : ∀ j i, L * (Fintype.card (Fin k → κ) * ((∏ t, (N - 1 + U t)) * V j i)) ≤ N * q i) :
    let Y' := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ×
      ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))) ×
      (↥full → Fin (tileRows d₀ (∏ i, q i))))
    2 * coordinateFee D κ W k m J d₀ N full q U V * R^3 ≤ Fintype.card Y' := by
  intro Y'
  let n := fun i => N * q i
  let r := tileRows d₀ (∏ i, q i)
  let size := Fintype.card (Fin r × AddChar (faceBox n) ℂ)
  let Y := JetIndex (fullᶜ).card J × ((↥full → D) × (W × (Fin k → Fin N)))
  have he : Fintype.card Y' = size ^ Fintype.card ↥full * Fintype.card Y := by
    unfold Y' size Y r n
    simp only [Fintype.card_prod, Fintype.card_fun, mul_pow]
    ac_rfl
  rw [he]
  unfold coordinateFee
  apply fee_slots
  intro j
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, AddChar.card_eq]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n₀)
  rw [show n₀.succ = 1 + n₀ by omega, ← Nat.mul_assoc, Nat.mul_comm (1+n₀)]
  refine (Nat.mul_le_mul_right _ hL).trans ?_
  exact fee_direction n (fun i => Fintype.card (Fin k → κ) *
    ((∏ t, (N - 1 + U t)) * V j i)) r L _ (fun i => NeZero.pos (N * q i)) hr (hs j)

end Q484.Compression

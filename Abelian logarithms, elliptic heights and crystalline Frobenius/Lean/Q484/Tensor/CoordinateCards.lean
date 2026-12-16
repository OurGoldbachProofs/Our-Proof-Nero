import Q484.Compression.CoordinateStreamBound

noncomputable section
namespace Q484.Tensor
open Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {σ Λ D W : Type} [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype D]
  [Fintype W] {n₀ N : ℕ} [NeZero N] (full : Finset σ)

theorem coordinate_card_A (q : Fin n₀ → ℕ) [∀ i, NeZero (N * q i)] :
    Fintype.card (↥full → AddChar (faceBox (fun i => N * q i)) ℂ) =
      (N ^ n₀ * ∏ i, q i) ^ full.card := by
  rw [Fintype.card_fun, Fintype.card_coe, AddChar.card_eq]
  simp [faceBox, Fintype.card_pi, Finset.prod_mul_distrib]

theorem coordinate_card_I (d₀ : ℕ) (q : Fin n₀ → ℕ) :
    Fintype.card (↥full → Fin (tileRows d₀ (∏ i, q i))) =
      tileRows d₀ (∏ i, q i) ^ full.card := by
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

theorem coordinate_card_Y (k J : ℕ) :
    Fintype.card (JetIndex (fullᶜ).card J × ((↥full → D) × (W × (Fin k → Fin N)))) =
      (if J = 0 then 0 else (J + (fullᶜ).card - 1).choose (fullᶜ).card) *
        (Fintype.card D ^ full.card * (Fintype.card W * N ^ k)) := by
  have hj (d : ℕ) : Fintype.card (JetIndex d J) =
      if J = 0 then 0 else (J+d-1).choose d := by
    rw [← jetIndices_card_eq]
    by_cases h : J = 0
    · subst J
      have he : jetIndices d 0 = ∅ := by ext f; simp [mem_jetIndices]
      simp [he]
    rw [ite_eq_right h]
    cases d with
    | zero => simp [jetIndices, h]
    | succ d => exact jetIndices_card _ _ (Nat.succ_pos _)
  rw [Fintype.card_prod, hj, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

private theorem coordinate_padding (d Q n f y : ℕ) (hQ : 0 < Q) :
    (d*n)^f * y ≤ (n*Q)^f * tileRows d Q ^ f * y ∧
    d^f * ((n*Q)^f * tileRows d Q ^ f * y) ≤ (d+Q-1)^f * ((d*n)^f * y) := by
  have hi : tileRows d Q * Q ≤ d + Q - 1 := Nat.div_mul_le_self _ _
  have he : (n*Q)^f * tileRows d Q ^ f * y = (tileRows d Q * Q)^f * (n^f*y) := by
    simp only [mul_pow]
    ring
  rw [he, mul_pow d n, Nat.mul_assoc]
  constructor
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (tileRows_cover d Q hQ) f)
  · rw [← Nat.mul_assoc (d^f) _ (n^f*y), ← Nat.mul_assoc ((d+Q-1)^f) _ (n^f*y),
      Nat.mul_comm (d^f)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi f))

theorem coordinate_card_compare (H : AddSubgroup (Fin n₀ → ZMod N)) [Fintype H]
    (m J k d₀ : ℕ) (e : Λ ≃ D × H) (q : Fin n₀ → ℕ) (hq : ∀ i, 0 < q i)
    [∀ i, NeZero (N * q i)] (hm : m * Nat.card H = d₀ * N ^ Fintype.card (Fin n₀)) :
    let A := ↥full → AddChar (faceBox (fun i => N * q i)) ℂ
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let Y := JetIndex (fullᶜ).card J × ((↥full → D) × (W × (Fin k → Fin N)))
    let X := ((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)
    Fintype.card X ≤ Fintype.card A * Fintype.card I * Fintype.card Y ∧
      d₀ ^ full.card * (Fintype.card A * Fintype.card I * Fintype.card Y) ≤
        (d₀ + (∏ i, q i) - 1) ^ full.card * Fintype.card X := by
  intro A I Y X
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hm
  have hx : Fintype.card X = (d₀ * N ^ n₀) ^ full.card * Fintype.card Y := by
    let a := (Equiv.prodAssoc (RetainedBox full m J × (↥full → Λ)) W (Fin k → Fin N)).trans
      (labelEquiv H full m J e (W × (Fin k → Fin N)))
    calc
      _ = Fintype.card ((↥full → H × Fin m) × Y) := Fintype.card_congr a
      _ = _ := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_prod,
          Fintype.card_fin, Nat.mul_comm (Fintype.card H), hm]
  unfold A I
  rw [hx, coordinate_card_A, coordinate_card_I]
  exact coordinate_padding _ _ _ _ _ (Finset.prod_pos fun i _ => hq i)

end Q484.Tensor

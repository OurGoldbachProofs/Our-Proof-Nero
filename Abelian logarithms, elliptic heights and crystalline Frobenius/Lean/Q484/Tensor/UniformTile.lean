import Q484.Tensor.TileFine

namespace Q484.Tensor
open Q484.Compression
open scoped Classical
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem uniformTile {σ Λ : Type} [Fintype σ] [DecidableEq σ] [Fintype Λ]
    {m₂ c₀ d₀ N₁ w baseDim m₁ V : ℕ} [NeZero N₁]
    (full : Finset σ) (q₀ : Fin w → ℕ) [∀ i, NeZero (N₁ * q₀ i)]
    (hfactor : m₂ * Fintype.card Λ = c₀ * d₀ * N₁ ^ w)
    (hlab : m₂ * Fintype.card Λ = N₁ ^ baseDim)
    (hsel : m₁ = baseDim * full.card) (hV : 2 ≤ V)
    (htile : (∏ i, q₀ i) * full.card * 2 * V^1000 ≤ d₀) :
    let A₀ := (↥full → AddChar (faceBox (fun i => N₁*q₀ i)) ℂ) × (↥full → Fin c₀)
    let I₀ := ↥full → Fin (tileRows d₀ (∏ i, q₀ i))
    N₁^m₁ ≤ Fintype.card A₀ * Fintype.card I₀ ∧
      (Fintype.card A₀:ℝ)*Fintype.card I₀ ≤ ((N₁^m₁:ℕ):ℝ)*(1+1/(V:ℝ)^1000) := by
  intro A₀ I₀
  let Q := ∏ i, q₀ i
  have hQ : 0 < Q := by
    apply Finset.prod_pos
    intro i _
    apply Nat.pos_of_ne_zero
    intro hz
    exact NeZero.ne (N₁ * q₀ i) (by rw [hz, mul_zero])
  have hraw : N₁^m₁ = (c₀*N₁^w)^full.card * d₀^full.card := by
    rw [hsel, pow_mul, ← hlab, hfactor, mul_right_comm c₀ d₀, mul_pow]
  have hpack : Fintype.card A₀ * Fintype.card I₀ =
      (c₀*N₁^w)^full.card * (tileRows d₀ Q * Q)^full.card := by
    unfold A₀ I₀ Q
    rw [Fintype.card_prod, coordinate_card_A, coordinate_card_I, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin]
    simp only [mul_pow]
    ring
  rw [← Nat.cast_mul, hpack, hraw]
  constructor
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (tileRows_cover d₀ Q hQ) _)
  · have hi : tileRows d₀ Q * Q ≤ d₀ + Q - 1 := Nat.div_mul_le_self _ _
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, Nat.cast_pow d₀]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine le_trans ?_ (tileFine htile hV)
    exact_mod_cast Nat.pow_le_pow_left hi full.card

end Q484.Tensor

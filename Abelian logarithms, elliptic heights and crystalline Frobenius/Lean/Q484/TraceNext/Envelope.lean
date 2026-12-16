import Q484.TraceNext.Station
import Q484.Tensor.SliceMatrix
import Q484.Smooth.SliceWord
import Q484.Compression.ChainOutput

namespace Q484.TraceNext
open Q484.Compression Q484.Smooth Q484.Tensor
set_option maxHeartbeats 2000000

theorem envelopeCost {B : ℝ} {d n U k a : ℕ}
    (hB : 2 ≤ B) (hd : (d:ℝ) ≤ B) (hn : n ≤ U) (hu : (U:ℝ)+1 ≤ B)
    (ha : (a:ℝ) ≤ B) :
    let R := B^(2*k+4)
    (a:ℝ) * ((d:ℝ) * R * ((d:ℝ)^n * ((n+1:ℕ):ℝ) * R^n) * R) ≤
      B^((2*k+7)*(U+3)) := by
  intro R
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 ≤ B := zero_le_one.trans h1
  have hnB : ((n+1:ℕ):ℝ) ≤ B := by
    push_cast
    exact (add_le_add_left (Nat.cast_le.mpr hn) _).trans hu
  have hr : 0 ≤ R := pow_nonneg h0 _
  calc
    _ ≤ B * (B * R * (B^n * B * R^n) * R) := by gcongr
    _ = B^(1 + (1 + (2*k+4) + (n + 1 + (2*k+4)*n) + (2*k+4))) := by
      unfold R
      simp only [pow_add, pow_mul, pow_one]
    _ ≤ _ := by
      apply pow_le_pow_right₀ h1
      nlinarith [Nat.mul_le_mul_left k hn]

theorem weightedError {L X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
    {n U k : ℕ} (Z V : L → Matrix X X ℂ)
    (terms : Fin n × Bool → List (ℂ × List L)) (corr : Fin n × Bool → Matrix X X ℂ)
    (out : Matrix E X ℂ) (input : Matrix X E ℂ)
    (B δ loss : ℝ) (hB : 2 ≤ B) (hδ : 0 ≤ δ)
    (hX : (Fintype.card X:ℝ) ≤ B) (hn : n ≤ U) (hk : k ≤ U) (hu : (U:ℝ)+1 ≤ B)
    (ha : (Fintype.card ((Fin n → Bool) × E × E):ℝ) ≤ B)
    (ht : ∀ s, ((terms s).length:ℝ) ≤ B)
    (hlen : ∀ s, ∀ t ∈ terms s, t.2.length ≤ k)
    (hw : ∀ s, ∀ t ∈ terms s, ‖t.1‖ ≤ B)
    (h : ∀ l i j, entryApprox B δ (Z l i j) (V l i j))
    (hc : ∀ s i j, ‖corr s i j‖ ≤ B)
    (ho : ∀ i j, ‖out i j‖ ≤ B) (hi : ∀ i j, ‖input i j‖ ≤ B)
    (hl : B^((2*k+7)*(U+3)) ≤ (2:ℝ)^loss) :
    let F := fun W => slice (fun s => station W (terms s) + corr s) word out input
    Real.sqrt (∑ a, ‖F Z a - F V a‖^2) ≤ δ * (2:ℝ)^loss := by
  intro F
  let R := B^(2*k+4)
  let d := Fintype.card X
  let C := (d:ℝ) * R * ((d:ℝ)^n * ((n+1:ℕ):ℝ) * R^n) * R
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 ≤ B := zero_le_one.trans h1
  have hR : B ≤ R := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by omega : 1 ≤ 2*k+4)
  have hR₀ := h0.trans hR
  have hC : 0 ≤ C := by unfold C; positivity
  have hbudget : (Fintype.card ((Fin n → Bool) × E × E):ℝ) * C ≤ (2:ℝ)^loss :=
    (envelopeCost hB hX hn hu ha (k := k)).trans hl
  have hδ' : 0 ≤ δ + 0 + 0 := by simpa
  have e := chain_output Z V terms corr word out input B R R C δ 0 0 loss h1 hδ' hR₀ hC
    (by simpa using h)
    (fun s => stationBound Z (terms s) (corr s) B k hB hX (ht s) (hlen s) (hw s)
      (fun l i j => (h l i j).1) (hc s))
    (fun s => stationBound V (terms s) (corr s) B k hB hX (ht s) (hlen s) (hw s)
      (fun l i j => (h l i j).2.1) (hc s))
    (fun i j => (ho i j).trans hR) (fun i j => (hi i j).trans hR)
    (fun s => stationCostBound (X := X) (terms s) B k hB hX (ht s) (hlen s) (hw s)
      ((add_le_add_left (Nat.cast_le.mpr hk) _).trans hu))
    (by intro w; rw [word_length]) hbudget
  simpa only [F, add_zero] using e

#print axioms weightedError
end Q484.TraceNext

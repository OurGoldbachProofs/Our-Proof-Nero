import Q484.Compression.PhysicalPacking
import Q484.Tensor.UniformDimensions

namespace Q484.Criterion
open Q484.Tensor Q484.Spectral Q484.Smooth Real
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem physical_uniform (Core : Type) [Fintype Core]
    {X H total N s d U V r : ℕ} [NeZero N]
    (data : Fin d ≃ sliceData H total N s) (hd : 0 < d)
    (hu : 2 ≤ U) (hv : U ≤ V) (hr : 0 < r) (hy : 0 < Fintype.card Core)
    (hx : X = N^total * Fintype.card Core) (hH : Fintype.card Core = H) (hX : X ≤ 2^(U/2))
    (hs : r*V^1000 ≤ N^total)
    (hf : 2^s*total*2*U^300 ≤ 2^s*(N/2^s))
    (haux : log d + log (Fintype.card Core) + 1 + 7*log 2 + 600*log U ≤ log r)
    (hsteps : total*s+1 ≤ U) :
    let a := uniformActive (N^total) r V
    let steps := total*s
    let repeatFactor := packingRepeat (Fintype.card (Fin a)) U
    let rankWidth := ⌊(Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊
    let stationC := logb 2 ((repeatFactor:ℝ)*Fintype.card (Fin r))
    let stationH := logb 2 ((packingBound (Fintype.card (Fin a)) repeatFactor steps:ℝ)*Fintype.card Core)
    let saving := (sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2
    a*r*Fintype.card Core ≤ 2^U ∧ a*r*Fintype.card Core+rankWidth ≤ 2^(2*U) ∧ 0 ≤ stationC ∧ 0 ≤ stationH ∧ stationC ≤ (U:ℝ) ∧
    saving = (sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2 ∧
    stationC + stationH ≤ (steps:ℝ) + log d / log 2 + ((U:ℝ)^100)⁻¹ ∧
    1 ≤ (steps:ℝ) - 2*stationH ∧ 0 < repeatFactor ∧
    ⌊(Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ rankWidth ∧
    (Fintype.card (Fin repeatFactor × Fin r):ℝ) ≤ exp (stationC * log 2) ∧
    (Fintype.card (Fin (packingBound (Fintype.card (Fin a)) repeatFactor steps) × Core):ℝ) ≤
      exp (stationH * log 2) ∧
    (rankWidth:ℝ) ≤ (Fintype.card (Fin repeatFactor × Fin r):ℝ) *
      Fintype.card (Fin (packingBound (Fintype.card (Fin a)) repeatFactor steps) × Core) *
        ((U:ℝ)^500)⁻¹ := by
  intro a steps repeatFactor rankWidth stationC stationH saving
  obtain ⟨ha,hcap,hsize,_,vol,gain⟩ := uniform_dimensions data hd hu hv hr hy hx hH hX hs hf haux
  have hw : rankWidth ≤ a*r*Fintype.card Core := by
    have hU : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
    apply Nat.cast_le (α := ℝ) |>.mp
    unfold rankWidth
    refine (Nat.floor_le (by positivity)).trans ?_
    simp only [Fintype.card_fin, Nat.cast_mul]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hU))
  refine ⟨hsize, ?_, physical_packing (Fin a) (Fin r) Core steps d U
    (by simpa only [Fintype.card_fin] using ha) (by simpa only [Fintype.card_fin] using hr)
    hy hd hu hsteps (by simpa only [Fintype.card_fin] using hcap)
    (by simpa only [Fintype.card_fin] using vol) (by simpa only [Fintype.card_fin] using gain)⟩
  calc
    _ ≤ 2^U + 2^U := Nat.add_le_add hsize (hw.trans hsize)
    _ = 2^(U+1) := by rw [pow_succ, Nat.mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end Q484.Criterion


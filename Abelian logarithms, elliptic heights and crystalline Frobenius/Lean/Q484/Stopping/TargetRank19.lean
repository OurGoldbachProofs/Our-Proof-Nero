import Q484.Stopping.TargetBad19
import Q484.Stopping.TargetLift
import Q484.Stopping.TargetEdgeScale19
import Q484.Stopping.TargetEdgeCard

namespace Q484.Stopping
open Q484.Smooth

set_option maxHeartbeats 1000000 in
theorem target_rank19 (Λ A R G W : Type) [Fintype Λ] [Fintype A] [Fintype R]
    [DecidableEq R] [Fintype G] [Fintype W] {d J k N m : ℕ} {x : ℝ} {bad : ℕ}
    (fr : W × (Fin k → Fin N) ≃ (R → JetIndex d J × G))
    (hx : 8 ≤ x) (hbad : bad * ⌊x⌋₊^40 ≤ 2 * Fintype.card G)
    (hr : Fintype.card R ≤ ⌈x⌉₊^2) (hk : 0 < k)
    (hedge : (2 * ⌈x⌉₊^19) * (k*m) ≤ N) :
    let s := Fintype.card Λ * (Fintype.card A * (Fintype.card R *
      (bad * (jetIndices d J).card) * Fintype.card (JetIndex d J × G) ^ (Fintype.card R - 1)))
    let edge := fun h => Fintype.card Λ * (Fintype.card A * (Fintype.card W * (N^(k-1)*h)))
    let X := Λ × ((A × (R → G)) × (R → JetIndex d J))
    ((s + edge (k*m) : ℕ):ℝ) / Fintype.card X ≤ (x^19)⁻¹ ∧
    ∀ u : Fin k → ℤ, (∀ i, (u i).natAbs ≤ m) →
      s + edge (∑ i, (u i).natAbs) ≤ s + edge (k*m) := by
  intro s edge X
  have hj : (jetIndices d J).card = Fintype.card (JetIndex d J) := by
    have hc := Fintype.card_congr (globalJetOrder Unit d J)
    simpa using hc.symm
  have hl : (2 * ⌈x⌉₊^19) * s ≤ Fintype.card X :=
    target_lift_card Λ A R G (JetIndex d J) (Nat.mul_le_mul_left bad hj.le)
      (target_bad_half19 hx hbad hr)
  have hc : Fintype.card X = Fintype.card Λ *
      ((Fintype.card A * N^k) * Fintype.card W) := by
    have hf := Fintype.card_congr fr
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,mul_pow] at hf
    unfold X
    simp only [Fintype.card_prod,Fintype.card_fun]
    calc
      _ = Fintype.card Λ * (Fintype.card A *
        (Fintype.card (JetIndex d J)^Fintype.card R * Fintype.card G^Fintype.card R)) := by ring
      _ = _ := by rw [← hf]; ring
  have he : (2 * ⌈x⌉₊^19) * edge (k*m) ≤ Fintype.card X := by
    rw [hc]
    exact target_edge_card _ _ _ k N (k*m) _ hedge hk
  constructor
  · have hn : ⌈x⌉₊^19 * (s + edge (k*m)) ≤ Fintype.card X := by
      rw [mul_add]
      rw [mul_assoc] at hl he
      omega
    have hp : 0 < x := by linarith
    by_cases hX : Fintype.card X = 0
    · rw [hX,Nat.cast_zero,div_zero]
      positivity
    have hX' : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX)
    rw [div_le_iff₀ hX',inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < x^19),mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (Nat.le_ceil x) 19)
      (Nat.cast_nonneg (s + edge (k*m)))).trans (by exact_mod_cast hn)
  · intro u hu
    have hsum : ∑ i, (u i).natAbs ≤ k*m := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i))
    unfold edge
    gcongr

end Q484.Stopping

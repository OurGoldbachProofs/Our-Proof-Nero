import GapsDenMass
open Finset Filter
open scoped Classical
namespace Gaps.Density
set_option maxHeartbeats 600000 in
theorem transfer_at {K N y : ℕ} (hK : 0 < K) {x a C D η : ℝ}
    (hx : 0 < x) (ha : 0 < a) (hC : 0 < C) (hD : 0 < D)
    (he : 0 < η) (small : η ≤ min 1 (x*a/2/((K+1:ℝ)*C*D)))
    (hn : 2/η ≤ Real.log N) (hN : 0 < N) (low : η * Real.log N < (y:ℝ) + 1)
    (high : (y:ℝ) ≤ η * Real.log N) :
      ∀ (S : Finset (Finset ℕ)) (A : Finset ℕ → ℝ) (w : Finset ℕ → ℕ → ℝ)
        (E : Finset ℕ → ℕ → Prop),
      x * (y:ℝ)^K ≤ S.card →
      (∀ H ∈ S, H ∈ (range (y+1)).powersetCard K) →
      (∀ U, 0 ≤ A U) →
      (∀ d ≤ 2*K, ∑ U ∈ (range (y+1)).powersetCard d, A U ≤ D * (y:ℝ)^d) →
      (∀ H ∈ S, ∀ n ∈ Ioc N (2*N), 0 ≤ w H n) →
      (∀ H ∈ S, a * N / Real.log N ^ K ≤ ∑ n ∈ Ioc N (2*N), if E H n then w H n else 0) →
      (∀ H ∈ S, ∀ H' ∈ S, ∑ n ∈ Ioc N (2*N), w H n * w H' n ≤
        C * N * A (H ∪ H') / Real.log N ^ (H ∪ H').card) →
      (∀ H ∈ S, ∀ t ∈ range (y+1) \ H, ∑ n ∈ Ioc N (2*N),
        (if Nat.Prime (n+t) then w H n else 0) ≤ C * N * A (insert t H) / Real.log N ^ (K+1)) →
      (x*a/2*(η/2)^K)^2/(((2*K+1:ℕ):ℝ)*3^(2*K)*C*D) * N ≤ (((Ioc N (2*N)).filter fun n => ∃ H ∈ S, E H n ∧ Clear H y n).card : ℝ) := by
  intro S A w E size sub pos mean nn first ov ex
  let b : ℝ := (K+1:ℝ)*C*D
  let u : ℝ := ((2*K+1:ℕ):ℝ)*3^(2*K)*C*D
  have hb : 0 < b := by unfold b; positivity
  have hu : 0 < u := by unfold u; positivity
  have hl : 0 < Real.log N := lt_of_lt_of_le (by positivity) hn
  have big := (div_le_iff₀' he).mp hn
  have yl := high.trans (mul_le_of_le_one_left hl.le (small.trans (min_le_left _ _)))
  have sq := second_bound hC.le hD.le hl yl S A w sub pos mean ov
  have cost := extra_bound hC.le hD.le hl S A w sub pos (mean (K+1) (by omega)) ex
  have loss : b * ((y:ℝ)/Real.log N)^(K+1) ≤ x*a/2 * ((y:ℝ)/Real.log N)^K := by
    have rat := (div_le_iff₀ hl).mpr high
    have bound := (le_div_iff₀' hb).mp (rat.trans (small.trans (min_le_right _ _)))
    rw [pow_succ, mul_comm (_ ^ K), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right bound (by positivity)
  have lower : η/2 * Real.log N ≤ (y:ℝ) := by linarith only [big,low]
  have bound := successful nn (fun n => ∃ H ∈ S, E H n ∧ Clear H y n) hu (fun H mem =>
    ⟨E H,first H mem,fun _ e c => ⟨H,mem,e,c⟩⟩) cost sq (by positivity)
    (mass_bound hx ha (by positivity) hl lower size loss) hN
  apply bound.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n mem
  exact mem_filter.mpr ((@Finset.mem_filter ℕ (fun a => ∃ H ∈ S, E H a ∧ Clear H y a) (fun _ => Classical.propDecidable _) _ _).mp mem)

set_option maxHeartbeats 600000 in
theorem transfer_all (K : ℕ) (hK : 0 < K) {x a C D : ℝ}
    (hx : 0 < x) (ha : 0 < a) (hC : 0 < C) (hD : 0 < D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      let y := ⌊η * Real.log N⌋₊
      ∀ (S : Finset (Finset ℕ)) (A : Finset ℕ → ℝ) (w : Finset ℕ → ℕ → ℝ)
        (E : Finset ℕ → ℕ → Prop),
      x * (y:ℝ)^K ≤ S.card →
      (∀ H ∈ S, H ∈ (range (y+1)).powersetCard K) →
      (∀ U, 0 ≤ A U) →
      (∀ d ≤ 2*K, ∑ U ∈ (range (y+1)).powersetCard d, A U ≤ D * (y:ℝ)^d) →
      (∀ H ∈ S, ∀ n ∈ Ioc N (2*N), 0 ≤ w H n) →
      (∀ H ∈ S, a * N / Real.log N ^ K ≤ ∑ n ∈ Ioc N (2*N), if E H n then w H n else 0) →
      (∀ H ∈ S, ∀ H' ∈ S, ∑ n ∈ Ioc N (2*N), w H n * w H' n ≤
        C * N * A (H ∪ H') / Real.log N ^ (H ∪ H').card) →
      (∀ H ∈ S, ∀ t ∈ range (y+1) \ H, ∑ n ∈ Ioc N (2*N),
        (if Nat.Prime (n+t) then w H n else 0) ≤ C * N * A (insert t H) / Real.log N ^ (K+1)) →
      δ * N ≤ (((Ioc N (2*N)).filter fun n => ∃ H ∈ S, E H n ∧ Clear H y n).card : ℝ) := by
  let b : ℝ := (K+1:ℝ)*C*D
  let u : ℝ := ((2*K+1:ℕ):ℝ)*3^(2*K)*C*D
  have hb : 0 < b := by unfold b; positivity
  have hu : 0 < u := by unfold u; positivity
  refine ⟨min 1 (x*a/2/b),by positivity,?_⟩
  intro η he small
  refine ⟨(x*a/2*(η/2)^K)^2/u,by positivity,?_⟩
  have t : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop (2/η)),eventually_gt_atTop 0] with N hn hN
  change 2/η ≤ Real.log N at hn
  have hl : 0 < Real.log N := lt_of_lt_of_le (by positivity) hn
  exact transfer_at hK hx ha hC hD he small hn hN (Nat.lt_floor_add_one _)
    (Nat.floor_le (by positivity))
#print axioms transfer_all
end Gaps.Density

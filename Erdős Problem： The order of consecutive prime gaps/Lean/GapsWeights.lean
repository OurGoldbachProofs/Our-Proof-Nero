import GapsUniform
open Finset Filter
open scoped Classical
namespace Gaps.Sieve

theorem UniformEstimates.weights (est : UniformEstimates) (D : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, |Real.log K / 64 - 3*m| ≤ D →
    ∃ w : ℕ, ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ A : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ W : ℕ, ∀ H : Fin K → ℕ, Good w W N H → (W:ℝ) ≤ Real.log N ^ A →
    ∃ ω : ℕ → ℝ, (∀ n ∈ Ioc N (2*N), 0 ≤ ω n ∧ ω n ≤ 1 ∧
      (0 < ω n → ∀ i p, Nat.Prime p → p ≤ ⌊(N:ℝ)^c⌋₊ → ¬ p ∣ n+H i)) ∧
      ∀ b < W, (∀ i, Nat.Coprime (b+H i) W) →
        (∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] then ω n else 0) =
          d * N / (W * varB W N ^ K) ∧
        ∃ μ, Moments m N H μ ∧ ∀ n ∈ Ioc N (2*N),
          (if n ≡ b [MOD W] then ω n else 0) = d * N / (W * varB W N ^ K) * μ n := by
  filter_upwards [est.bounded D] with m hm
  intro K hK
  obtain ⟨w,c,C,hc,hC,raw⟩ := hm K hK
  refine ⟨w,c,C⁻¹,hc,by positivity,fun A => ?_⟩
  filter_upwards [raw A,eventually_gt_atTop 1,varB_pos] with N classes hN hv
  intro W H good size
  have hW := good.pos
  have hB := hv _ hW
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let S := (range W).filter fun b => ∀ i, Nat.Coprime (b+H i) W
  choose! f mom bound using fun b (hb : b ∈ S) => classes W b H good size (mem_filter.mp hb).2
  let scale : ℝ := C⁻¹ * N / (W * varB W N ^ K)
  have hs : 0 < scale := by unfold scale; positivity
  let ω := fun n => if n % W ∈ S then scale * f (n%W) n else 0
  refine ⟨ω,?_,?_⟩
  · intro n nt
    unfold ω
    split
    · next h =>
        refine ⟨mul_nonneg hs.le ((mom _ h).nonneg n),?_,fun pos =>
          ((bound _ h n nt).2 (pos_of_mul_pos_right pos hs.le)).2⟩
        refine (mul_le_mul_of_nonneg_left (bound _ h n nt).1 hs.le).trans ?_
        apply le_of_eq
        unfold scale
        field_simp
    · simp
  · intro b hb cop
    have bmem : b ∈ S := mem_filter.mpr ⟨mem_range.mpr hb,cop⟩
    have factor : ∀ n ∈ Ioc N (2*N), (if n ≡ b [MOD W] then ω n else 0) = scale * f b n := by
      intro n nt
      by_cases eq : n ≡ b [MOD W]
      · have r : n % W = b := (show n % W = b % W from eq).trans (Nat.mod_eq_of_lt hb)
        rw [if_pos eq]; unfold ω; rw [r,if_pos bmem]
      · have z : f b n = 0 := le_antisymm
          (le_of_not_gt fun p => eq ((bound _ bmem n nt).2 p).1) ((mom _ bmem).nonneg n)
        simp [eq,z]
    refine ⟨?_,f b,mom _ bmem,factor⟩
    rw [sum_congr rfl factor,← mul_sum,(mom _ bmem).norm,mul_one]
#print axioms UniformEstimates.weights
end Gaps.Sieve

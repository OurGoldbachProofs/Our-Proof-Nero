import GapsSieveRoughBound
import GapsSieveRoughClass
import GapsSieveRoughSupport
open Finset Filter
namespace Gaps.Sieve
noncomputable section
variable {K N W p b w : ℕ}

def RoughQuad (K N w : ℕ) : Prop :=
  ∀ (W b : ℕ) (H : Fin K → ℕ), Good w W N H →
  ∀ (U : ℝ) (f : (Fin K → ℕ) → ℝ), 0 ≤ U →
  (∀ d ∈ box K W N, |f d| ≤ U) →
  (∀ d ∈ box K W N, f d ≠ 0 → (∏ i, (d i:ℝ)) ≤ (N:ℝ)^(9/20:ℝ)) →
  |(∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] then poly W N H f n ^ 2 else 0) -
    N/(W:ℝ) * diag W N f| ≤ U^2 * ((N:ℝ)^(0.96:ℝ) + N/(W:ℝ) * (1 * mass W N ^ K))

theorem rough_quad_point (quad : RoughQuad K N w) (hp : p.Prime) (hw : ¬ p ∣ W) (hN : 1<N)
    (H : Fin K → ℕ) (good : Good w W N H) (i : Fin K) (b : ℕ) :
    (∑ n ∈ Ioc N (2*N), if p ∣ n + H i then (if n ≡ b [MOD W] then raw W N H n else 0) else 0) ≤
    (roughConst K * (Real.log p / Real.log N))^2 *
    ((N:ℝ)^(0.96:ℝ) + 2 * (N/(↑(W*p):ℝ)) * mass (W*p) N ^K) := by
  obtain ⟨r,_,hr,hclass⟩ := rough_class hp hw b (H i)
  have g : Good w (W*p) N H :=
    ⟨Nat.mul_pos good.pos hp.pos,
      fun q a c => dvd_mul_of_dvd_left (good.small q a c) _,
      fun q a c => good.inj q a (fun h => c (dvd_mul_of_dvd_left h _)),good.bound⟩
  have f : ∀ d ∈ box K (W*p) N, |roughCoeff N p r H d| ≤ roughConst K * (Real.log p / Real.log N) :=
    fun d hd => rough_coeff_bound H d
      (fun j => (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hd j)).1).1) hN hp i hr
  have u : 0 ≤ roughConst K * (Real.log p / Real.log N) := by
    have := varA_nonneg K
    have := Real.log_natCast_nonneg N
    have := Real.log_natCast_nonneg p
    unfold roughConst
    positivity
  have hu := quad (W*p) r H g _ _ u f (fun _ hd => rough_support hp hN hd)
  have du := mul_le_mul_of_nonneg_left (rough_diag _ f)
    (show (0:ℝ) ≤ N/(↑(W*p):ℝ) by positivity)
  rw [hclass]
  have eq : (∑ n ∈ Ioc N (2*N), if n ≡ r [MOD W*p] then raw W N H n else 0) =
      ∑ n ∈ Ioc N (2*N), if n ≡ r [MOD W*p] then poly (W*p) N H (roughCoeff N p r H) n ^ 2 else 0 := by
    apply sum_congr rfl
    intro n _
    split
    · exact rough_class_poly H hp hw hN ‹_›
    · rfl
  rw [eq]
  linarith only [(le_abs_self _).trans hu,du]

#print axioms rough_quad_point
end
end Gaps.Sieve

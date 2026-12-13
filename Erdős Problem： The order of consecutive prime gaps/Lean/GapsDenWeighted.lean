import GapsClassAPI
import GapsDenAPI
import GapsMean
open Finset Filter
open scoped Classical
namespace Gaps.Density

theorem mean_add (K : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
    ∀ y : ℕ, 0 < y → ∀ d ≤ K, ∑ U ∈ (range (y+1)).powersetCard d,
      (singular P U + 1) ≤ D * (y:ℝ)^d := by
  obtain ⟨C,hC,mean⟩ := singular_mean K
  refine ⟨C + 2^K,by positivity,?_⟩
  intro P hp y hy d hd
  rw [sum_add_distrib, add_mul]
  refine add_le_add (mean P hp y hy d hd) ?_
  simp only [sum_const, nsmul_eq_mul, mul_one, card_powersetCard,card_range]
  have a : Nat.choose (y+1) d ≤ (y+1)^d := Nat.choose_le_pow _ _
  calc
    _ ≤ ((y+1:ℕ):ℝ)^d := by exact_mod_cast a
    _ ≤ (2*(y:ℝ))^d := by gcongr; exact_mod_cast (show y+1 ≤ 2*y by omega)
    _ ≤ _ := by rw [mul_pow]; gcongr; norm_num

theorem weighted {m K N y z : ℕ} {a c : ℝ}
    (ha : 0 < a) (hn : 1 < N) (hz : 2 ≤ z) (hlog : Real.log z ≤ c*Real.log N)
    (hy : (y:ℝ) ≤ Real.log N)
    (moments : ∀ h : Fin K → ℕ, StrictMono h → Admissible h → (∀ i, (h i:ℝ) ≤ Real.log N) →
    ∃ μ, Moments m N h μ ∧ ∀ n ∈ Ioc N (2*N),
      a*N/Real.log N^K*μ n ≤ 1 ∧ (0 < μ n → ∀ i p, Nat.Prime p →
        p ≤ ⌊(N:ℝ)^c⌋₊ → ¬ p ∣ n+h i)) :
    ∃ w : Finset ℕ → ℕ → ℝ,
    (∀ H, Eligible K y H → ∀ h : Fin K → ℕ, StrictMono h → H = univ.image h →
      ∃ b : ℝ, a*N / Real.log N ^ K ≤ b ∧ ∃ μ, Moments m N h μ ∧
        ∀ n ∈ Ioc N (2*N), w H n = b * μ n) ∧
    ∀ H, Eligible K y H → ∀ n ∈ Ioc N (2*N), 0 ≤ w H n ∧ w H n ≤ 1 ∧
      (0 < w H n → ∀ p ∈ (z+1).primesBelow, ∀ t ∈ H, ¬ p ∣ n+t) := by
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hz' : z ≤ ⌊(N:ℝ)^c⌋₊ := by
    apply Nat.le_floor
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow (by positivity)]
    exact hlog
  choose! f hf using fun H (el : Eligible K y H) => el.2
  have avail (H) (el : Eligible K y H) := moments (f H) (hf H el).1 (hf H el).2.2
    (fun i => le_trans (b := (y:ℝ)) (by
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ((mem_powersetCard.mp el.1).1
        (by rw [show (f H i ∈ H) = (f H i ∈ univ.image (f H)) from congrArg (fun X => f H i ∈ X) (hf H el).2.1]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩)))) hy)
  choose! μ mμ bμ using avail
  refine ⟨fun H n => a*N / Real.log N ^ K * μ H n,?_,?_⟩
  · intro H el h mono eq
    have same : h = f H := by
      apply (mono.range_inj_of_wellFoundedLT (hf H el).1).mp
      simpa only [coe_image,coe_univ,Set.image_univ] using congrArg (fun S : Finset ℕ => (S : Set ℕ)) (eq.symm.trans (hf H el).2.1)
    subst h
    exact ⟨_,le_rfl,μ H,mμ H el,fun _ _ => rfl⟩
  · intro H el n nt
    refine ⟨mul_nonneg (by positivity) ((mμ H el).nonneg n),(bμ H el n nt).1,?_⟩
    intro pos p hp t ht
    rw [(hf H el).2.1] at ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    have hp' := Nat.mem_primesBelow.mp hp
    exact (bμ H el n nt).2 (pos_of_mul_pos_right pos (by positivity)) i p hp'.2
      ((Nat.le_of_lt_succ hp'.1).trans hz')
#print axioms weighted
end Gaps.Density

import Mathlib

namespace Q484.Signed
open PowerSeries
open scoped ENat

private theorem finite_action_repeat {M : Type*} [Finite M] (f : ℕ → M) :
    ∃ i j : ℕ, i < j ∧ f i = f j := by
  have hn : ¬ Function.Injective f := by
    intro h
    have : Finite ℕ := Finite.of_injective f h
    exact not_finite ℕ
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,h,hne⟩ := hn
  rcases lt_or_gt_of_ne hne with hi | hi
  · exact ⟨i,j,hi,h⟩
  · exact ⟨j,i,hi,h.symm⟩

private theorem finite_avoids_prime (p : ℕ) [Fact p.Prime]
    {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] [Finite M]
    (q : Ideal (PowerSeries ℤ_[p])) [hp : q.IsPrime] (hq : q.height = 1) (x : M) :
    ∃ a : PowerSeries ℤ_[p], a ∉ q ∧ a • x = 0 := by
  by_cases hx : X ∈ q
  · have he : Ideal.span {(X : PowerSeries ℤ_[p])} = RingHom.ker constantCoeff := by
      ext f
      rw [Ideal.mem_span_singleton, X_dvd_iff, RingHom.mem_ker]
    have : (Ideal.span {(X : PowerSeries ℤ_[p])}).IsPrime := by
      rw [he]
      exact RingHom.ker_isPrime _
    have heq : Ideal.span {(X : PowerSeries ℤ_[p])} = q := by
      apply eq_of_le_of_not_lt (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
      intro hlt
      have hpos := Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero (X_ne_zero (R := ℤ_[p])))
      have hbad : (1 : ℕ∞) + 1 ≤ 1 :=
        (add_le_add hpos (le_refl 1)).trans
          ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hq.le)
      exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) hbad
    obtain ⟨i,j,hij,h⟩ := finite_action_repeat (fun n => (n : PowerSeries ℤ_[p]) • x)
    refine ⟨(i : PowerSeries ℤ_[p]) - j, ?_, by rw [sub_smul]; exact sub_eq_zero.mpr h⟩
    rw [← heq, he, RingHom.mem_ker, map_sub, map_natCast, map_natCast, sub_eq_zero]
    exact_mod_cast hij.ne
  · obtain ⟨i,j,hij,h⟩ := finite_action_repeat (fun n => (X : PowerSeries ℤ_[p]) ^ n • x)
    refine ⟨X ^ i - X ^ j, ?_, by rw [sub_smul]; exact sub_eq_zero.mpr h⟩
    have hu : IsUnit (1 - (X : PowerSeries ℤ_[p]) ^ (j-i)) := by
      rw [isUnit_iff_constantCoeff, map_sub, map_one, map_pow, constantCoeff_X,
        zero_pow (by omega : j-i ≠ 0), sub_zero]
      exact isUnit_one
    have ht : (X : PowerSeries ℤ_[p]) ^ i - X ^ j = X ^ i * (1 - X ^ (j-i)) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hij.le]
    rw [ht]
    intro hmem
    rcases hp.mem_or_mem hmem with hi | hj
    · exact hx (hp.mem_of_pow_mem i hi)
    · exact hp.ne_top (q.eq_top_of_isUnit_mem hj hu)

theorem finite_localization_zero (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] [Finite M] (q : Ideal (PowerSeries ℤ_[p]))
    [q.IsPrime] (hq : q.height = 1) : Subsingleton (LocalizedModule q.primeCompl M) := by
  have hz (y : LocalizedModule q.primeCompl M) : y = 0 := by
    induction y using LocalizedModule.induction_on with
    | _ x s =>
      obtain ⟨a, ha, he⟩ := finite_avoids_prime p q hq x
      let t : q.primeCompl := ⟨a, ha⟩
      rw [← LocalizedModule.mk_cancel_common_right s t x]
      change LocalizedModule.mk (a • x) (s * t) = 0
      rw [he, LocalizedModule.zero_mk]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Q484.Signed




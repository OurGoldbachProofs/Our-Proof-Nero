import Mathlib

namespace Q484.Rank
open Polynomial Filter Topology

/-- A rational function regular and vanishing at zero has an algebraic
normalized limit along the sequence of p-power multiples. -/
theorem kernel_limit {K L : Type} [Field K] [NontriviallyNormedField L]
    [CharZero L] [Algebra K L] (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (a b : Polynomial K) (ha : a.eval 0 = 0) (hb : b.eval 0 ≠ 0)
    (n : ℕ) (hn : 0 < n) (v : L) (f : ℕ → L)
    (hf : ∀ m : ℕ, b.eval (m : K) ≠ 0 → f m = algebraMap K L (a.eval (m : K) / b.eval (m : K)))
    (ht : Tendsto (fun k : ℕ => ((p : L)^k)⁻¹ * f (p^k * n)) atTop (𝓝 ((n : L) * v))) :
    ∃ c : K, v = algebraMap K L c := by
  obtain ⟨d, hd⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero a).trans ha)
  have hu : Tendsto (fun k : ℕ => algebraMap K L ((p^k * n : ℕ) : K)) atTop (𝓝 0) := by
    simpa only [map_natCast, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).mul_const (n : L)
  have he (g : Polynomial K) :
      Tendsto (fun k : ℕ => algebraMap K L (g.eval ((p^k * n : ℕ) : K))) atTop
        (𝓝 (algebraMap K L (g.eval 0))) := by
    simpa only [Function.comp_def, eval_map_apply, eval_zero_map] using
      (((g.map (algebraMap K L)).continuous.tendsto 0).comp hu)
  have hb' : algebraMap K L (b.eval 0) ≠ 0 := by
    intro h
    exact hb ((algebraMap K L).injective (h.trans (map_zero _).symm))
  have hne : ∀ᶠ k : ℕ in atTop, algebraMap K L (b.eval ((p^k * n : ℕ) : K)) ≠ 0 :=
    (he b).eventually (isOpen_compl_singleton.mem_nhds hb')
  refine ⟨d.eval 0 / b.eval 0, ?_⟩
  apply mul_left_cancel₀ (show (n : L) ≠ 0 by exact_mod_cast hn.ne')
  rw [map_div₀]
  apply tendsto_nhds_unique ht
  apply (((he d).div (he b) hb').const_mul (n : L)).congr'
  filter_upwards [hne] with k hk
  have hbk : b.eval ((p^k * n : ℕ) : K) ≠ 0 := fun h => hk (by rw [h, map_zero])
  rw [hf _ hbk, hd, eval_mul, eval_X, map_div₀, map_mul, map_natCast, Nat.cast_mul,
    Nat.cast_pow]
  have hp' : (p : L) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Pi.div_apply]
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero k hp'), one_mul]

end Q484.Rank

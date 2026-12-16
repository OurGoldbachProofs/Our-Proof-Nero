import Mathlib

namespace Q484.Crystal
open Filter PowerSeries IsLocalRing

variable {A F K : Type*} [CommRing A] [NontriviallyNormedField F] [NormedField K]
  [NormedAlgebra F K] [CompleteSpace F]

theorem finite_evaluation (i : A →+* F) (z : K) (L : IntermediateField F K)
    [FiniteDimensional F L] (hz : z ∈ L)
    (f : PowerSeries A →+* K)
    (hf : ∀ s : PowerSeries A, HasSum
      (fun n : ℕ => algebraMap F K (i (s.coeff n)) * z ^ n) (f s)) :
    ∃ g : PowerSeries A →+* L, ∀ s, (g s : K) = f s := by
  have mem (s : PowerSeries A) : f s ∈ L := by
    have : FiniteDimensional F L.toSubalgebra.toSubmodule := inferInstanceAs
      (FiniteDimensional F L)
    apply L.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional.mem_of_tendsto (hf s)
    apply Filter.Eventually.of_forall
    intro t
    exact L.sum_mem fun n _ => L.mul_mem (L.algebraMap_mem _) (L.toSubalgebra.pow_mem hz n)
  exact ⟨f.codRestrict L.toSubring mem, fun _ => rfl⟩

private theorem finite_ultra_bound (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (g : ℕ → K) (B : ℝ) (hB : 0 ≤ B) (h : ∀ n, ‖g n‖ ≤ B) (t : Finset ℕ) :
    ‖∑ n ∈ t, g n‖ ≤ B := by
  induction t using Finset.induction_on with
  | empty => simpa using hB
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (ultra _ _).trans (max_le (h a) ih)

omit [CompleteSpace F] in
theorem finite_evaluation_small [IsLocalRing A]
    (i : A →+* F) (z : K) (hz : ‖z‖ < 1)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)
    (s : PowerSeries A) (y : K)
    (hf : HasSum (fun n : ℕ => algebraMap F K (i (s.coeff n)) * z ^ n) y) :
    ‖y‖ ≤ 1 ∧ (s ∈ maximalIdeal (PowerSeries A) → ‖y‖ < 1) := by
  have h : ‖y‖ ≤ max ‖algebraMap F K (i (constantCoeff s))‖ ‖z‖ := by
    apply le_of_tendsto hf.norm
    apply Filter.Eventually.of_forall
    apply finite_ultra_bound ultra _ _ (le_max_of_le_right (norm_nonneg _))
    intro n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [norm_mul,norm_pow,pow_succ]
      exact le_max_of_le_right ((mul_le_of_le_one_left (by positivity) (hb _)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)))
  refine ⟨h.trans (max_le (hb _) hz.le),fun hs => h.trans_lt (max_lt (hr _ ?_) hz)⟩
  by_contra hn
  exact hs (isUnit_iff_constantCoeff.mpr ((residue_ne_zero_iff_isUnit _).mp hn))

end Q484.Crystal



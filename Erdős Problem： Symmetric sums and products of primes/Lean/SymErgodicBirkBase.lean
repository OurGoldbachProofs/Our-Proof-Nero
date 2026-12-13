import Mathlib
open MeasureTheory Filter Topology
namespace SymPrime
variable {X : Type*} [MeasurableSpace X] {T : X → X} {f : X → ℝ}
def unboundedSums (T : X → X) (f : X → ℝ) := {x | ∀ m : ℕ, ∃ n : ℕ, (m:ℝ) < birkhoffSum T f n x}
theorem unbounded_meas (ht : Measurable T) (hf : Measurable f) :
    MeasurableSet (unboundedSums T f) := by
  unfold unboundedSums
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro n
  apply measurableSet_lt measurable_const
  unfold birkhoffSum
  exact Finset.measurable_fun_sum _ fun i _ => hf.comp (ht.iterate i)

theorem unbounded_inv (T : X → X) (f : X → ℝ) :
    T ⁻¹' unboundedSums T f = unboundedSums T f := by
  ext x
  change (∀ m : ℕ, ∃ n : ℕ, (m:ℝ) < birkhoffSum T f n (T x)) ↔
    ∀ m : ℕ, ∃ n : ℕ, (m:ℝ) < birkhoffSum T f n x
  constructor
  · intro h m
    obtain ⟨k,hk⟩ := exists_nat_gt ((m:ℝ) - f x)
    obtain ⟨n,hn⟩ := h k
    refine ⟨n+1,?_⟩
    rw [birkhoffSum_succ_apply']
    linarith
  · intro h m
    obtain ⟨k,hk⟩ := exists_nat_gt ((m:ℝ) + f x)
    obtain ⟨n,hn⟩ := h k
    cases n with
    | zero => simp at hn; exact (not_lt.mpr (Nat.cast_nonneg k) hn).elim
    | succ n =>
      rw [birkhoffSum_succ_apply'] at hn
      exact ⟨n,by linarith⟩

theorem unbounded_pos {x : X} (h : x ∈ unboundedSums T f) : 0 < birkhoffSumSup T f x := by
  obtain ⟨n,hn⟩ := h 0
  simp only [Nat.cast_zero] at hn
  exact lt_of_lt_of_le (show (0:EReal) < (↑(birkhoffSum T f n x : ℝ) : EReal) by exact_mod_cast hn)
    (le_iSup (fun k => (↑(birkhoffSum T f k x : ℝ) : EReal)) n)
end SymPrime

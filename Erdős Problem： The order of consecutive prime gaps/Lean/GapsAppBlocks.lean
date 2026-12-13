import GapsAppBase
import GapsAppBlock
import GapsAppBlockEstimate
import GapsAppBlockDensity
open Filter Topology
namespace GapsApp
open Blocks

theorem blocks_exist : ∃ D : ℕ → ℕ, (∀ n, 0 < D n) ∧
    Tendsto (fun n : ℕ => (D n : ℝ) / Real.log n) atTop (𝓝 1) ∧
    (∀ n, D n > D (n+1) → D (n+1)=D (n+2) ∧ (0<n → D (n-1)=D n)) ∧
    ∀ k : ℕ, Dense (fun n => StrictMono (fun i : Fin k => D (n+i.val))) := by
  have growth : Tendsto (fun n => start (n+1) - start n) atTop atTop := by
    have h : Tendsto start atTop atTop :=
      tendsto_atTop_mono (fun n => inc.id_le n) tendsto_id
    apply (blockLength_tendsto.comp h).congr'
    filter_upwards with n
    change ⌊Real.sqrt (Real.log (start n))⌋₊ + 4 = start (n+1) - start n
    rw [Blocks.next]
    omega
  refine ⟨gap,?_,blockEstimate gap (fun n => start (index n)) bounds,descent,?_⟩
  · intro n
    exact lt_of_lt_of_le (Nat.zero_lt_succ _) (bounds n).2.2.1
  · intro k
    exact block_density inc rfl growth k (P := fun n => StrictMono (fun i : Fin k => gap (n+i.val)))
      (fun _ _ lo hi => increasing lo hi)

#print axioms blocks_exist
end GapsApp

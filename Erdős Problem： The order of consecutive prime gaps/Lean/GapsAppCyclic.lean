import GapsAppCyclicCore
import GapsAppResidue
open Filter Topology
namespace GapsApp

theorem cyclic_exists (k : ℕ) (hk : 0 < k) :
    ∃ D : ℕ → ℕ, (∀ n, 0 < D n) ∧
      Tendsto (fun n : ℕ => (D n : ℝ) / Real.log n) atTop (𝓝 1) ∧
      (∀ l : ℕ, ∀ᶠ n in atTop, good D l n) ∧ (occurs D k).ncard ≤ k := by
  obtain ⟨D,hp,hl,hd,ho⟩ := residue_exists k hk
  exact cyclic_of_residue k hk D hp hl hd ho

#print axioms cyclic_exists
end GapsApp

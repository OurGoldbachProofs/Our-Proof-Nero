import Q473Plus.Exact.TransposeRank
namespace Q473Plus.Exact
open Matrix Module
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
set_option maxHeartbeats 800000

def coreSpace : Submodule ℚ_[p] (N → ℚ_[p]) where
  carrier := {x | ∀ g ∈ residualGroup H, rationalAction H g x = x}
  add_mem' := fun hx hy g hg => by rw [map_add,hx g hg,hy g hg]
  zero_mem' := fun g _ => map_zero _
  smul_mem' := fun c _ hx g hg => by rw [map_smul,hx g hg]

theorem fixed_rank (semi : CompletelyReducible (rationalAction H))
    (P : Module.End ℚ_[p] (N → ℚ_[p])) (proj : ∀ x, P (P x) = P x)
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    (fix : ∀ x, x ∈ LinearMap.range P ↔ ∀ g ∈ ⋂ n, closedLevel H n, rationalTranspose H g x = x) :
    finrank ℚ_[p] (LinearMap.range P) = finrank ℚ_[p] (coreSpace H) := by
  obtain ⟨Q,cq,hq,fq⟩ := stable_projection (rationalAction H)
    (fun W : {W // simpleUnder (rationalAction H) ⊤ W} => W.val)
    (simple_cover _ semi) (fun W => W.property) (residualGroup H)
  have eq : LinearMap.range Q = coreSpace H := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩ g hg
      exact hq g hg y
    · exact fun h => ⟨x,fq x h⟩
  rw [← eq]
  rw [← residual_set] at fix
  let A := fun g : residualGroup H => (algebraMap ℤ_[p] ℚ_[p]).mapMatrix g.val.val.val
  apply le_antisymm
  · apply transpose_rank_le (fun g => (A g)ᵀ) P Q
    · intro g x
      exact (comm g.val x).trans ((fix (P x)).mp ⟨x,rfl⟩ g.val g.property)
    · intro x h
      apply fq
      intro g hg
      have e := h ⟨g,hg⟩
      rw [transpose_transpose] at e
      exact e
  · apply transpose_rank_le A Q P
    · intro g x
      exact (cq g.val x).trans (hq g.val g.property x)
    · intro x h
      obtain ⟨y,rfl⟩ := (fix x).mpr (fun g hg => h ⟨g,hg⟩)
      exact proj y
end Q473Plus.Exact

import Mathlib

open LieAlgebra

namespace Q473Plus.Cad

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [IsSemisimple k L]

theorem ideal_center_zero (D : LieIdeal k L) (x : L) (hx : x ∈ D)
    (hc : ∀ y ∈ D, ⁅x,y⁆ = 0) : x = 0 := by
  have h : x ∈ LieAlgebra.center k L := by
    apply (LieModule.mem_maxTrivSubmodule k L L x).2
    intro y
    have hy : y ∈ D ⊔ Dᶜ := by rw [sup_compl_eq_top]; exact LieSubmodule.mem_top _
    obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hy
    have hm : ⁅b,x⁆ ∈ D ⊓ Dᶜ := by
      refine ⟨D.lie_mem hx, ?_⟩
      rw [← lie_skew, ← neg_lie]
      exact Dᶜ.lie_mem hb
    rw [inf_compl_eq_bot] at hm
    rw [add_lie, (LieSubmodule.mem_bot _).mp hm, add_zero, ← lie_skew, hc a ha, neg_zero]
  rw [LieAlgebra.center_eq_bot] at h
  exact (LieSubmodule.mem_bot _).mp h

end Q473Plus.Cad

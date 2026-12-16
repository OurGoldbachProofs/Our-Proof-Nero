import Q473Plus.Cad.Preserve

open LieAlgebra

namespace Q473Plus.Cad

theorem central_modulo {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [IsSemisimple k L] (D : LieIdeal k L) (x : L) (hx : ∀ y, ⁅x,y⁆ ∈ D) : x ∈ D := by
  have h : x ∈ retainedSum D ⊔ D := by rw [retained_sup]; exact LieSubmodule.mem_top _
  obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp h
  have hz : a = 0 := by
    apply ideal_center_zero (retainedSum D) a ha
    intro y hy
    have he : ⁅b,y⁆ = 0 := by
      rw [← lie_skew, (retained_iff_commutes D y).1 hy b hb, neg_zero]
    have hm : ⁅a,y⁆ ∈ retainedSum D ⊓ D :=
      ⟨(retainedSum D).lie_mem hy, by simpa [add_lie, he] using hx y⟩
    rw [disjoint_iff.mp (retained_disjoint_kernel D)] at hm
    exact (LieSubmodule.mem_bot _).mp hm
  simpa [hz] using hb

end Q473Plus.Cad

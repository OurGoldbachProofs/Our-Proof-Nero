import Q473Plus.Cad.Center
import Q473Plus.Cad.Factors

open LieAlgebra

namespace Q473Plus.Cad

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [IsSemisimple k L]

theorem retained_disjoint_kernel (D : LieIdeal k L) : Disjoint (retainedSum D) D := by
  apply le_compl_iff_disjoint_right.mp
  apply iSup_le
  intro i
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  exact (i.property.1.ne_iff_eq_bot inf_le_left).mp fun h => i.property.2 (inf_eq_left.mp h)

theorem retained_iff_commutes (D : LieIdeal k L) (x : L) :
    x ∈ retainedSum D ↔ ∀ y ∈ D, ⁅x,y⁆ = 0 := by
  have hd (z : L) (hz : z ∈ retainedSum D) (y : L) (hy : y ∈ D) : ⁅z,y⁆ = 0 := by
    have hm : ⁅z,y⁆ ∈ retainedSum D ⊓ D := by
      refine ⟨?_, D.lie_mem hy⟩
      rw [← lie_skew, ← neg_lie]
      exact (retainedSum D).lie_mem hz
    rw [disjoint_iff.mp (retained_disjoint_kernel D)] at hm
    exact (LieSubmodule.mem_bot _).mp hm
  refine ⟨hd x, ?_⟩
  intro hc
  have h : x ∈ retainedSum D ⊔ D := by rw [retained_sup]; exact LieSubmodule.mem_top _
  obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp h
  have he : b = 0 := by
    apply ideal_center_zero D b hb
    intro y hy
    simpa only [add_lie, hd a ha y hy, zero_add] using hc y hy
  simpa [he] using ha

theorem preserves_retained (D : LieIdeal k L) (g : L ≃ₗ⁅k⁆ L)
    (h : ∀ y ∈ D, g.symm y ∈ D) (x : L) (hx : x ∈ retainedSum D) :
    g x ∈ retainedSum D := by
  apply (retained_iff_commutes D _).2
  intro y hy
  have he := congrArg g ((retained_iff_commutes D x).1 hx _ (h y hy))
  rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero] at he
  exact he

end Q473Plus.Cad

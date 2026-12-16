import Q473Plus.Elliptic.Improvement

namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact
open scoped commutatorElement
variable {R G : Type*} [CommRing R] [Group G]

theorem unit_cancel {L : Submodule R (Triple R)} {x : Triple R} {a : R}
    (ha : IsUnit a) (hx : a • x ∈ L) : x ∈ L := by
  obtain ⟨u,hu⟩ := ha
  rw [← hu] at hx
  have h := L.smul_mem (↑(u⁻¹) : R) hx
  rwa [← mul_smul,Units.inv_mul,one_smul] at h

theorem exact_step (C : Chart R G) (H : Subgroup G) (r : R)
    (small : r ∈ Ring.jacobson R)
    (fg : (moduleOf C H).FG)
    (power : D (moduleOf C H) ≤ times r (moduleOf C H)) :
    moduleOf C ⁅H,H⁆ = times (2 : R) (D (moduleOf C H)) := by
  let L := moduleOf C H
  let M := moduleOf C ⁅H,H⁆
  let T := times (2 : R) (D L)
  have finite : T.FG := by
    have h := Submodule.FG.map₂ (bracket R) fg fg
    rw [Submodule.map₂_eq_span_image2] at h
    exact h.map _
  apply le_antisymm (upper C H)
  apply Submodule.le_of_le_smul_of_le_jacobson finite (le_refl (Ring.jacobson R))
  apply Submodule.map_le_iff_le_comap.mpr
  apply bracketSpan_le
  rintro _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩
  change (2 : R) • comm (C.t g) (C.t h) ∈ M ⊔ Ring.jacobson R • T
  apply unit_cancel (C.unit (g*h))
  have hc := inM C (Subgroup.commutator_mem_commutator hg hh)
  rw [comm_formula,smul_add,smul_comm (2 : R) (C.a (g*h))] at hc
  have he := times_comm
    (L.add_mem (L.smul_mem (C.a g) (inM C hh)) (L.smul_mem (C.a h) (inM C hg)))
    (power (inD (inM C hg) (inM C hh)))
  obtain ⟨z,hz,ez⟩ := mem_times.mp he
  refine Submodule.mem_sup.mpr ⟨_,hc,-(r • ((2 : R) • z)),?_,?_⟩
  · apply Submodule.neg_mem
    exact Submodule.smul_mem_smul small (mem_times.mpr ⟨_,hz,rfl⟩)
  · rw [smul_comm r (2 : R),ez]
    abel

end Q473Plus.Elliptic.Theta

import Q473Plus.Elliptic.Theta

namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact
open scoped commutatorElement
variable {R G : Type*} [CommRing R] [Group G] (C : Chart R G)

theorem upper (H : Subgroup G) :
    moduleOf C ⁅H,H⁆ ≤ times (2 : R) (D (moduleOf C H)) := by
  let L := moduleOf C H
  let T := times (2 : R) (D L)
  have inside : ∀ x ∈ T, x ∈ L := by
    rintro _ ⟨x,hx,rfl⟩
    exact L.smul_mem (2 : R) (lie C H hx)
  have stable : ∀ x ∈ T, ∀ y ∈ T, comm x y ∈ T := by
    intro x hx
    rintro _ ⟨y,hy,rfl⟩
    have eq : comm x (scale R (2 : R) y) = (2 : R) • comm x y :=
      map_smul (bracket R x) (2 : R) y
    exact ⟨_,inD (inside x hx) (lie C H hy),eq.symm⟩
  let K : Subgroup G := {
    carrier := {g | C.t g ∈ T}
    one_mem' := by change C.t 1 ∈ T; rw [C.one]; exact T.zero_mem
    inv_mem' := by
      intro x hx
      change C.t x⁻¹ ∈ T
      rw [C.inv]
      exact T.neg_mem hx
    mul_mem' := by
      intro x y hx hy
      change C.t (x*y) ∈ T
      rw [C.mul]
      exact T.add_mem (T.add_mem (T.smul_mem _ hy) (T.smul_mem _ hx))
        (stable _ hx _ hy) }
  have h : ⁅H,H⁆ ≤ K := by
    apply Subgroup.commutator_le.mpr
    intro g hg h hh
    change C.t ⁅g,h⁆ ∈ T
    rw [comm_formula]
    have d : comm (C.t g) (C.t h) ∈ D L := inD (inM C hg) (inM C hh)
    exact ⟨_,(D L).add_mem ((D L).smul_mem _ d)
      (inD (L.add_mem (L.smul_mem _ (inM C hh)) (L.smul_mem _ (inM C hg)))
        (lie C H d)),rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,rfl⟩
  exact h hg

theorem lower (H : Subgroup G) :
    times (2 : R) (times (2 : R) (D (moduleOf C H))) ≤ moduleOf C ⁅H,H⁆ := by
  let L := moduleOf C ⁅H,H⁆
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.map_le_iff_le_comap.mpr
  apply bracketSpan_le
  rintro _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩
  have hm := L.add_mem (inM C (Subgroup.commutator_mem_commutator hg hh))
    (inM C (Subgroup.commutator_mem_commutator (H.inv_mem hg) (H.inv_mem hh)))
  rw [paired] at hm
  obtain ⟨u,hu⟩ := C.unit (g*h)
  rw [← hu] at hm
  have h' := L.smul_mem (↑(u⁻¹) : R) hm
  rw [← mul_smul,Units.inv_mul,one_smul] at h'
  exact h'

end Q473Plus.Elliptic.Theta

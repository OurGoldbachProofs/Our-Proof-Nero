import Mathlib

noncomputable section
namespace Q473Plus.Exact

variable {R L D I : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup D] [Module R D]

/-- The joint image of all the differences, over the integral lattice. -/
def differenceLattice (a : I → L →ₗ[R] L) : Submodule R L :=
  ⨆ i, LinearMap.range (a i - LinearMap.id)

theorem kills_differenceLattice (a : I → L →ₗ[R] L) (f : L →ₗ[R] D) :
    differenceLattice a ≤ LinearMap.ker f ↔ ∀ i x, f (a i x) = f x := by
  rw [differenceLattice, iSup_le_iff]
  constructor
  · intro h i x
    have hx := h i (LinearMap.mem_range_self (a i - LinearMap.id) x)
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      map_sub, sub_eq_zero] using hx
  · intro h i y hy
    obtain ⟨x,rfl⟩ := hy
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, h i x, sub_self]

/-- Evaluation identifies fixed points with characters on the coinvariants.
The target can in particular be the divisible module Q_p/Z_p. -/
def fixedQuotientEquiv {X : Type*} [AddCommGroup X]
    (a : I → L →ₗ[R] L) (E : X ≃+ (L →ₗ[R] D)) (F : AddSubgroup X)
    (fixed : ∀ x, x ∈ F ↔ ∀ i y, E x (a i y) = E x y) :
    F ≃+ ((L ⧸ differenceLattice a) →ₗ[R] D) where
  toFun x := (differenceLattice a).liftQ (E x.val)
    ((kills_differenceLattice a _).mpr ((fixed _).mp x.property))
  invFun f := ⟨E.symm (f.comp (differenceLattice a).mkQ), by
    rw [fixed, E.apply_symm_apply, ← kills_differenceLattice]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]⟩
  left_inv x := by
    apply Subtype.ext
    change E.symm (((differenceLattice a).liftQ (E x.val) _).comp
      (differenceLattice a).mkQ) = x.val
    rw [Submodule.liftQ_mkQ, E.symm_apply_apply]
  right_inv f := by
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := (differenceLattice a).mkQ_surjective z
    change E (E.symm (f.comp (differenceLattice a).mkQ)) x = _
    rw [E.apply_symm_apply]
    rfl
  map_add' x y := by
    apply LinearMap.ext
    intro z
    obtain ⟨t,rfl⟩ := (differenceLattice a).mkQ_surjective z
    change E (x.val + y.val) t = E x.val t + E y.val t
    rw [map_add, LinearMap.add_apply]

end Q473Plus.Exact

import Mathlib

/-! Q484, lines 676–702. Splitting the domain of the functions into cosets,
the scalar from a representative, and exact transport of stations and endpoints.
No finiteness or choice of Fourier basis is needed for this step. -/

namespace Q484.Compression

noncomputable section

variable {S : Type*} [AddCommGroup S] (T : AddSubgroup S)

def cosetRep (q : S ⧸ T) : S :=
  Classical.choose (QuotientAddGroup.mk'_surjective T q)

@[simp] theorem cosetRep_mk (q : S ⧸ T) :
    QuotientAddGroup.mk' T (cosetRep T q) = q :=
  Classical.choose_spec (QuotientAddGroup.mk'_surjective T q)

theorem cosetOffset_mem (x : S) :
    x - cosetRep T (QuotientAddGroup.mk' T x) ∈ T := by
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' T (x - cosetRep T (QuotientAddGroup.mk' T x)) = 0
  rw [map_sub, cosetRep_mk, sub_self]

def cosetSplit : S ≃ (S ⧸ T) × T where
  toFun x := (QuotientAddGroup.mk' T x, ⟨_, cosetOffset_mem T x⟩)
  invFun z := cosetRep T z.1 + z.2.val
  left_inv x := by
    change cosetRep T (QuotientAddGroup.mk' T x) +
      (x - cosetRep T (QuotientAddGroup.mk' T x)) = x
    rw [add_comm, sub_add_cancel]
  right_inv := by
    rintro ⟨q, t⟩
    have ht : QuotientAddGroup.mk' T t.val = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr t.property
    have hq : QuotientAddGroup.mk' T (cosetRep T q + t.val) = q := by
      rw [map_add, cosetRep_mk, ht, add_zero]
    apply Prod.ext
    · exact hq
    · apply Subtype.ext
      change cosetRep T q + t.val -
        cosetRep T (QuotientAddGroup.mk' T (cosetRep T q + t.val)) = t.val
      rw [hq, add_comm, add_sub_cancel_right]

@[simp] theorem cosetSplit_symm (q : S ⧸ T) (t : T) :
    (cosetSplit T).symm (q,t) = cosetRep T q + t.val := rfl

variable (R : Type*) [CommSemiring R]

def cosetReindex : (S → R) ≃ₗ[R] ((S ⧸ T) → T → R) where
  toFun f q t := f ((cosetSplit T).symm (q,t))
  invFun g x := g ((cosetSplit T x).1) ((cosetSplit T x).2)
  left_inv f := by
    funext x
    change f ((cosetSplit T).symm (cosetSplit T x)) = f x
    rw [Equiv.symm_apply_apply]
  right_inv g := by
    funext q t
    change g ((cosetSplit T ((cosetSplit T).symm (q,t))).1)
      ((cosetSplit T ((cosetSplit T).symm (q,t))).2) = g q t
    rw [Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem cosetReindex_apply (f : S → R) (q : S ⧸ T) (t : T) :
    cosetReindex T R f q t = f (cosetRep T q + t.val) := rfl

theorem cosetReindex_mul (χ : S → R) (hχ : ∀ x y, χ (x + y) = χ x * χ y)
    (f : S → R) (q : S ⧸ T) (t : T) :
    cosetReindex T R (χ * f) q t =
      χ (cosetRep T q) * (χ t.val * cosetReindex T R f q t) := by
  rw [cosetReindex_apply, Pi.mul_apply, hχ, mul_assoc, cosetReindex_apply]

def cosetTransport (A : Module.End R (S → R)) :
    Module.End R ((S ⧸ T) → T → R) :=
  (cosetReindex T R).toLinearMap.comp (A.comp (cosetReindex T R).symm.toLinearMap)

@[simp] theorem cosetTransport_apply (A : Module.End R (S → R)) (f : S → R) :
    cosetTransport T R A (cosetReindex T R f) = cosetReindex T R (A f) := by
  change cosetReindex T R (A ((cosetReindex T R).symm (cosetReindex T R f))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem cosetTransport_mul (χ : S → R) (hχ : ∀ x y, χ (x + y) = χ x * χ y)
    (g : (S ⧸ T) → T → R) (q : S ⧸ T) (t : T) :
    cosetTransport T R (LinearMap.mul R (S → R) χ) g q t =
      χ (cosetRep T q) * (χ t.val * g q t) := by
  change cosetReindex T R (χ * (cosetReindex T R).symm g) q t = _
  rw [cosetReindex_mul T R χ hχ, LinearEquiv.apply_symm_apply]

theorem cosetTransport_endpoints {X Y : Type*} [AddCommMonoid X] [Module R X]
    [AddCommMonoid Y] [Module R Y] (input : X →ₗ[R] (S → R))
    (output : (S → R) →ₗ[R] Y) (A : Module.End R (S → R)) :
    (output.comp (cosetReindex T R).symm.toLinearMap).comp
      ((cosetTransport T R A).comp ((cosetReindex T R).toLinearMap.comp input)) =
      output.comp (A.comp input) := by
  ext x
  change output ((cosetReindex T R).symm
    (cosetTransport T R A (cosetReindex T R (input x)))) = output (A (input x))
  rw [cosetTransport_apply, LinearEquiv.symm_apply_apply]

end
end Q484.Compression

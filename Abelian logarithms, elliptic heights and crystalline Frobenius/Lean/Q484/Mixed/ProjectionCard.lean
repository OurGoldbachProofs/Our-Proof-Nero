import Q484.Mixed.Fiber
import Q484.Mixed.ComplexTorus
import Q484.Readout.Basis

open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

variable {K F I T : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
  {A : AbelianVariety K} (E : VectorExtension A)
  {N : ℕ} [NeZero N] (label : (I ⊕ T → ZMod N) →+ vectorPoints E T F)
  {C : Type*} [AddCommGroup C] (expE : (I → ℂ) →+ C)
  (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
  (k : schemePoints E.total (Over.mk (fieldSpecMap K F)) →+ C)
  (ki : Function.Injective k)
  (hl : ∀ w, k (label w).1 = periodValue expE N (fun i => w (.inl i)))

include ker ki hl in
theorem same_projection (v w : I ⊕ T → ZMod N) :
    E.project _ (label v).1 = E.project _ (label w).1 ↔
    (fun i => v (.inl i)) = (fun i => w (.inl i)) := by
  have killed (z : I ⊕ T → ZMod N) : N • (label z).1 = 0 := by
    have hz : N • z = 0 := by
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
    have h : N • label z = 0 := by rw [← map_nsmul, hz, map_zero]
    exact congrArg Prod.fst h
  constructor
  · intro hp
    have he := vector_project_injective E (NeZero.ne N)
      ((killed v).trans (killed w).symm) hp
    apply periodMap_injective expE ker N
    exact (hl v).symm.trans ((congrArg k he).trans (hl w))
  · intro h
    apply congrArg (E.project _)
    apply ki
    rw [hl, hl, h]

include ker ki hl in
theorem projection_card [Fintype T] (w : I ⊕ T → ZMod N) :
    Nat.card {v : I ⊕ T → ZMod N // E.project _ (label v).1 = E.project _ (label w).1} =
      N ^ Fintype.card T := by
  classical
  let e : {v : I ⊕ T → ZMod N // E.project _ (label v).1 = E.project _ (label w).1} ≃
      (T → ZMod N) := {
    toFun := fun v i => v.val (.inr i)
    invFun := fun y => ⟨Sum.elim (fun i => w (.inl i)) y,
      (same_projection E label expE ker k ki hl _ w).mpr rfl⟩
    left_inv := by
      intro v
      apply Subtype.ext
      funext i
      cases i with
      | inl i => exact congrFun ((same_projection E label expE ker k ki hl _ w).mp v.property).symm i
      | inr i => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

end Q484.Mixed


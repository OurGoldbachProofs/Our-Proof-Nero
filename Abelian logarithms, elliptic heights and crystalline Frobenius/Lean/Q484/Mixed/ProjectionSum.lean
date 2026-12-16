import Q484.Mixed.ProjectionCard

open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Q484.Mixed

theorem projection_sum {K F I T : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    [Fintype I] [Fintype T] {A : AbelianVariety K} (E : VectorExtension A)
    {N : ℕ} [NeZero N] (label : (I ⊕ T → ZMod N) →+ vectorPoints E T F)
    {C : Type*} [AddCommGroup C] (expE : (I → ℂ) →+ C)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (k : schemePoints E.total (Over.mk (fieldSpecMap K F)) →+ C)
    (ki : Function.Injective k)
    (hl : ∀ w, k (label w).1 = periodValue expE N (fun i => w (.inl i)))
    (f : A.pointsOver F → ℝ) (v : I ⊕ T → ZMod N) :
    (∑ w : I ⊕ T → ZMod N, f (E.project _ (label (w + v)).1)) =
      (N : ℝ) ^ Fintype.card T *
        ∑ w : I → ZMod N, f (E.project _ (label (Sum.elim w 0)).1) := by
  classical
  let e : ((I → ZMod N) × (T → ZMod N)) ≃ (I ⊕ T → ZMod N) := {
    toFun := fun w => Sum.elim w.1 w.2
    invFun := fun w => (w ∘ Sum.inl, w ∘ Sum.inr)
    left_inv := fun _ => rfl
    right_inv := fun w => by funext i; cases i <;> rfl }
  refine (Equiv.sum_comp (Equiv.addRight v) (fun w => f (E.project _ (label w).1))).trans ?_
  rw [← Equiv.sum_comp e (fun w => f (E.project _ (label w).1)), Fintype.sum_prod_type,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hh (z : T → ZMod N) : E.project _ (label (e (w,z))).1 =
      E.project _ (label (Sum.elim w 0)).1 :=
    (same_projection E label expE ker k ki hl _ _).mpr rfl
  simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    nsmul_eq_mul, Nat.cast_pow]

end Q484.Mixed


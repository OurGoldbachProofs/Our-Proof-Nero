import Mathlib

namespace Q484.Signed

open MvPolynomial

noncomputable section

variable (ι : Type*) {K : Type*} [Field K]

private def cmPairProduct (K : Type*) [Field K] :
    Sym2 ι → MvPolynomial (ι ⊕ Sym2 ι) K :=
  Sym2.lift ⟨fun i j : ι =>
    (X (Sum.inl i) : MvPolynomial (ι ⊕ Sym2 ι) K) * X (Sum.inl j),
    by intro i j; exact mul_comm _ _⟩

private def cmShiftHom (c : K) :
    MvPolynomial (ι ⊕ Sym2 ι) K →ₐ[K] MvPolynomial (ι ⊕ Sym2 ι) K :=
  aeval (Sum.elim (fun i : ι => X (Sum.inl i)) (fun h : Sym2 ι =>
    X (Sum.inr h) + C c * cmPairProduct ι K h))

private theorem cmShiftHom_q (c : K) (i : ι) :
    cmShiftHom ι c (X (.inl i)) = X (.inl i) := by
  unfold cmShiftHom
  rw [aeval_X]
  rfl

private theorem cmShiftHom_h (c : K) (i j : ι) :
    cmShiftHom ι c (X (.inr s(i, j))) =
      X (.inr s(i, j)) + C c * (X (.inl i) * X (.inl j)) := by
  unfold cmShiftHom
  rw [aeval_X]
  rfl

private theorem cmShiftHom_cancel (c d : K) (h : d = -c) :
    (cmShiftHom ι c).comp (cmShiftHom ι d) = AlgHom.id K _ := by
  subst d
  ext t
  cases t with
  | inl i => simp only [AlgHom.comp_apply, cmShiftHom_q, AlgHom.id_apply]
  | inr z =>
    induction z using Sym2.inductionOn with
    | _ i j =>
      simp only [AlgHom.comp_apply, cmShiftHom_h, map_add, map_mul,
        cmShiftHom_q, AlgHom.id_apply, map_neg]
      have hc : cmShiftHom ι c (C c) = C c := (cmShiftHom ι c).commutes c
      rw [hc, neg_mul, add_neg_cancel_right]

/-- The signed rank-one modification of the generic symmetric matrix. -/
def cmTranslate (c : K) :
    MvPolynomial (ι ⊕ Sym2 ι) K ≃ₐ[K] MvPolynomial (ι ⊕ Sym2 ι) K :=
  AlgEquiv.ofAlgHom (cmShiftHom ι c) (cmShiftHom ι (-c))
    (cmShiftHom_cancel ι c (-c) rfl) (cmShiftHom_cancel ι (-c) c (neg_neg c).symm)

@[simp] theorem cmTranslate_q (c : K) (i : ι) :
    cmTranslate ι c (X (.inl i)) = X (.inl i) :=
  cmShiftHom_q ι c i

@[simp] theorem cmTranslate_h (c : K) (i j : ι) :
    cmTranslate ι c (X (.inr s(i, j))) =
      X (.inr s(i, j)) + C c * (X (.inl i) * X (.inl j)) :=
  cmShiftHom_h ι c i j

theorem cmTranslate_irreducible_iff (c : K) (p : MvPolynomial (ι ⊕ Sym2 ι) K) :
    Irreducible (cmTranslate ι c p) ↔ Irreducible p :=
  MulEquiv.irreducible_iff (cmTranslate ι c)

end

end Q484.Signed

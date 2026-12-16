import Mathlib

namespace Q484.Signed

open MvPolynomial

noncomputable section

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private def rankShift {R : Type*} [CommRing R] (x : Sym2 ι → R) (v : ι → R)
    (t : R) (z : Sym2 ι) : R :=
  x z + t * Sym2.lift ⟨fun i j => v i * v j, fun _ _ => mul_comm _ _⟩ z

omit [Fintype ι] [DecidableEq ι] in
private theorem rankShift_apply {R : Type*} [CommRing R] (x : Sym2 ι → R)
    (v : ι → R) (t : R) (a b : ι) :
    rankShift x v t s(a, b) = x s(a, b) + t * (v a * v b) := rfl

/-- Invariance under every polynomial rank-one shift implies constancy,
including in characteristic two. -/
theorem rankOneConstant (f : MvPolynomial (Sym2 ι) K)
    (h : ∀ (x : Sym2 ι → MvPolynomial (Sym2 ι) K)
      (v : ι → MvPolynomial (Sym2 ι) K) (t : MvPolynomial (Sym2 ι) K),
      aeval (fun z => x z + t * (Sym2.lift
        ⟨fun i j => v i * v j, fun _ _ => mul_comm _ _⟩ z)) f = aeval x f) :
    ∃ c : K, f = C c := by
  let e (i a : ι) : MvPolynomial (Sym2 ι) K := if a = i then 1 else 0
  have shift (x : Sym2 ι → MvPolynomial (Sym2 ι) K)
      (v : ι → MvPolynomial (Sym2 ι) K) (t : MvPolynomial (Sym2 ι) K) :
      aeval (rankShift x v t) f = aeval x f := h x v t
  have single (x : Sym2 ι → MvPolynomial (Sym2 ι) K)
      (z : Sym2 ι) (t : MvPolynomial (Sym2 ι) K) :
      aeval (fun w => x w + if w = z then t else 0) f = aeval x f := by
    induction z using Sym2.ind with
    | _ i j =>
      by_cases hij : i = j
      · subst j
        refine Eq.trans ?_ (shift x (e i) t)
        suffices heq : (fun w => x w + if w = s(i, i) then t else 0) =
            rankShift x (e i) t by rw [heq]
        funext w
        induction w using Sym2.ind with
        | _ a b =>
          by_cases ha : a = i <;> by_cases hb : b = i <;>
            simp [rankShift_apply, e, ha, hb]
      · suffices heq : (fun w => x w + if w = s(i, j) then t else 0) =
            rankShift (rankShift (rankShift x (e i + e j) t) (e i) (-t)) (e j) (-t) by
          rw [heq, shift, shift, shift]
        funext w
        induction w using Sym2.ind with
        | _ a b =>
          simp only [rankShift_apply, Pi.add_apply, e, Sym2.eq_iff]
          by_cases hai : a = i
          · subst a
            by_cases hbi : b = i
            · subst b
              simp [hij] <;> ring
            · by_cases hbj : b = j <;> simp [hij, Ne.symm hij, hbi, hbj]
          · by_cases hbi : b = i
            · subst b
              by_cases haj : a = j <;> simp [hai, haj, hij, Ne.symm hij] <;> ring
            · by_cases haj : a = j <;> by_cases hbj : b = j <;>
                simp [hai, haj, hbi, hbj, Ne.symm hij] <;> ring
  have partialEval (s : Finset (Sym2 ι)) :
      aeval (fun w => if w ∈ s then (X w : MvPolynomial (Sym2 ι) K) else 0) f =
        aeval (fun _ => (0 : MvPolynomial (Sym2 ι) K)) f := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert z s hz ih =>
      refine Eq.trans ?_ ih
      let x (w : Sym2 ι) : MvPolynomial (Sym2 ι) K := if w ∈ s then X w else 0
      have heq : (fun w => if w ∈ insert z s then (X w : MvPolynomial (Sym2 ι) K) else 0) =
          (fun w => x w + if w = z then X z else 0) := by
        funext w
        by_cases hw : w = z <;> simp [x, hw, hz]
      rw [heq]
      exact single x z (X z)
  refine ⟨aeval (fun _ : Sym2 ι => (0 : K)) f, ?_⟩
  have hzero : aeval (fun _ : Sym2 ι => (0 : MvPolynomial (Sym2 ι) K)) =
      (Algebra.ofId K (MvPolynomial (Sym2 ι) K)).comp
        (aeval (fun _ : Sym2 ι => (0 : K))) := by
    ext z
    simp
  have hall := partialEval Finset.univ
  simp only [Finset.mem_univ, ite_true, aeval_X_left, AlgHom.id_apply] at hall
  rw [hzero] at hall
  exact hall

end
end Q484.Signed

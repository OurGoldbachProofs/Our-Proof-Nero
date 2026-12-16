import Q484.Height.Congruence

namespace Q484.Signed

open MvPolynomial Q484.Height
open scoped Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private noncomputable def cmSub (B : Matrix ι ι K) :
    MvPolynomial (ι ⊕ Sym2 ι) K →ₐ[K] MvPolynomial (ι ⊕ Sym2 ι) K :=
  aeval (Sum.elim (fun i => X (Sum.inl i))
    (symmCongruence B (fun p => X (Sum.inr p))))

private theorem cmSub_cancel (B D : Matrix ι ι K) (h : B * D = 1) :
    (cmSub B).comp (cmSub D) = AlgHom.id K (MvPolynomial (ι ⊕ Sym2 ι) K) := by
  let R := MvPolynomial (ι ⊕ Sym2 ι) K
  let x : Sym2 ι → R := fun p => X (Sum.inr p)
  let A := (algebraMap K R).mapMatrix B
  let E := (algebraMap K R).mapMatrix D
  let H := Matrix.of fun i j : ι => x s(i,j)
  have hinv : A * E = 1 := by
    unfold A E
    rw [← map_mul, h, map_one]
  have hm : (Matrix.of fun i j : ι => symmCongruence B x s(i,j)) = Aᵀ * H * A := by
    ext i j
    rfl
  ext p : 1
  cases p with
  | inl i => simp [cmSub]
  | inr p =>
    induction p using Sym2.ind with
    | _ i j =>
      have he : cmSub B (symmCongruence D x s(i,j)) =
          symmCongruence D (symmCongruence B x) s(i,j) := by
        simp [cmSub, symmCongruence_apply, Matrix.mul_apply, x, R]
      rw [AlgHom.comp_apply]
      have hd : cmSub D (X (Sum.inr s(i,j))) = symmCongruence D x s(i,j) := by
        unfold cmSub
        rw [aeval_X]
        rfl
      rw [hd, he, symmCongruence_apply, hm]
      change (Eᵀ * (Aᵀ * H * A) * E) i j = x s(i,j)
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hinv, Matrix.mul_one,
        ← Matrix.mul_assoc, ← Matrix.transpose_mul, hinv, Matrix.transpose_one, Matrix.one_mul]
      rfl

/-- Congruence on the generic symmetric form, fixing the logarithm coordinates. -/
noncomputable def cmChange (B D : Matrix ι ι K) (h : B * D = 1) (h' : D * B = 1) :
    MvPolynomial (ι ⊕ Sym2 ι) K ≃ₐ[K] MvPolynomial (ι ⊕ Sym2 ι) K :=
  AlgEquiv.ofAlgHom (cmSub B) (cmSub D) (cmSub_cancel B D h) (cmSub_cancel D B h')

variable (B D : Matrix ι ι K) (h : B * D = 1) (h' : D * B = 1)

theorem cmChange_q (i : ι) :
    cmChange B D h h' (X (Sum.inl i)) = X (Sum.inl i) := by
  change cmSub B _ = _
  simp [cmSub]

theorem cmChange_h (i j : ι) :
    cmChange B D h h' (X (Sum.inr s(i,j))) =
      symmCongruence B (fun p => X (Sum.inr p)) s(i,j) := by
  change cmSub B _ = _
  unfold cmSub
  rw [aeval_X]
  rfl

theorem cmChange_block_det {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ↪ ι) :
    cmChange B D h h' (Matrix.det (Matrix.of fun i j : κ =>
      X (Sum.inr s(e i,e j)))) =
      Matrix.det (Matrix.of fun i j : κ =>
        symmCongruence B (fun p => (X (Sum.inr p) : MvPolynomial (ι ⊕ Sym2 ι) K))
          s(e i,e j)) := by
  let f := (cmChange B D h h').toAlgHom.toRingHom
  change f _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  exact cmChange_h B D h h' (e i) (e j)

end Q484.Signed

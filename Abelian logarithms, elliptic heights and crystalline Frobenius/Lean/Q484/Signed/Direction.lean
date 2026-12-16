import Mathlib

namespace Q484.Signed
open MvPolynomial

variable {ι α β K L : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

noncomputable def blockReg {R : Type*} [CommRing R]
    (e : α ↪ ι) (x : ι ⊕ Sym2 ι → R) (u : Bool) : R :=
  (Matrix.of fun i j => x (.inr s(e i, e j)) +
    if u then x (.inl (e i)) * x (.inl (e j)) else 0).det

private theorem eval_blockReg (e : α ↪ ι) (x : ι ⊕ Sym2 ι → L) (u : Bool) :
    (aeval x : MvPolynomial (ι ⊕ Sym2 ι) K →ₐ[K] L)
      (blockReg e X u) = blockReg e x u := by
  unfold blockReg
  rw [AlgHom.map_det]
  apply congrArg Matrix.det
  ext i j
  cases u <;> simp

/- §8, lines 3731–3750. In an adapted basis the projective pair is
(det H, det(H + qqᵀ)). Choose a coordinate in the second block alone.
The two pairs at the specialization become (1,1) and (1,2). -/
theorem block_direction_ne (e : α ↪ ι) (f : β ↪ ι) (b : β)
    (hout : ∀ i, e i ≠ f b) (x : ι ⊕ Sym2 ι → L)
    (hi : AlgebraicIndependent K x) :
    blockReg e x false * blockReg f x true ≠
      blockReg e x true * blockReg f x false := by
  classical
  intro he
  let y : ι ⊕ Sym2 ι → L := Sum.elim
    (fun i => if i = f b then 1 else 0) (fun z => if z.IsDiag then 1 else 0)
  have hpoly : blockReg e (X : ι ⊕ Sym2 ι → MvPolynomial (ι ⊕ Sym2 ι) K) false *
      blockReg f X true = blockReg e X true * blockReg f X false := by
    apply (algebraicIndependent_iff_injective_aeval.mp hi)
    simpa only [map_mul, eval_blockReg] using he
  have hs := congrArg (aeval y : MvPolynomial (ι ⊕ Sym2 ι) K →ₐ[K] L) hpoly
  simp only [map_mul, eval_blockReg] at hs
  have hu (u : Bool) : blockReg e y u = 1 := by
    unfold blockReg
    rw [← Matrix.det_one (n := α) (R := L)]
    apply congrArg Matrix.det
    ext i j
    simp [y, hout, Sym2.mk_isDiag_iff, e.injective.eq_iff, Matrix.one_apply]
  have hv (u : Bool) : blockReg f y u = if u then 1 + 1 else 1 := by
    let d : β → L := fun i => if i = b then (if u then 1 + 1 else 1) else 1
    have hdiag : blockReg f y u = (Matrix.diagonal d).det := by
      unfold blockReg
      apply congrArg Matrix.det
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i = b <;> cases u <;>
          simp [d, y, Sym2.mk_isDiag_iff, f.injective.eq_iff, hi]
      · have hn : i = b → j ≠ b := fun h h' => hij (h.trans h'.symm)
        by_cases hi : i = b
        · simp [y, Sym2.mk_isDiag_iff, f.injective.eq_iff, hij, hn hi,
            Matrix.diagonal_apply]
        · simp [y, Sym2.mk_isDiag_iff, f.injective.eq_iff, hij, hi,
            Matrix.diagonal_apply]
    rw [hdiag, Matrix.det_diagonal]
    simp [d]
  simp [hu, hv] at hs

end Q484.Signed

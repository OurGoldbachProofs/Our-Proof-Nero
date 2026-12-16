import Q484.Stopping.Hermite

/-! L1214. The integral kernel of a block system with a nonsingular square
pivot minor, using an integral solution matrix after clearing denominators. -/

namespace Q484.Stopping

variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
  {L : Submodule ℤ (Fin n ⊕ J → ℤ)}
  {A : Matrix (Fin n) (Fin n) ℤ} {B C : Matrix (Fin n) J ℤ}
  {D H : ℤ}

private lemma pivotExt
    (hL : ∀ x, x ∈ L ↔ A.mulVec (x ∘ Sum.inl) + B.mulVec (x ∘ Sum.inr) = 0)
    (hA : A.det ≠ 0) (x y : L)
    (h : ∀ j, (x : Fin n ⊕ J → ℤ) (.inr j) = (y : Fin n ⊕ J → ℤ) (.inr j)) :
    x = y := by
  have hx := (hL _).mp x.property
  have hy := (hL _).mp y.property
  have he : (x : Fin n ⊕ J → ℤ) ∘ Sum.inr = (y : Fin n ⊕ J → ℤ) ∘ Sum.inr :=
    funext h
  rw [he] at hx
  have hv := congrArg A.adjugate.mulVec (add_right_cancel (hx.trans hy.symm))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at hv
  apply Subtype.ext
  funext k
  cases k with
  | inl i =>
    have hi := congrFun hv i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hi
    exact mul_left_cancel₀ hA hi
  | inr j => exact h j

theorem pivotBasis
    (hL : ∀ x, x ∈ L ↔ A.mulVec (x ∘ Sum.inl) + B.mulVec (x ∘ Sum.inr) = 0)
    (hA : A.det ≠ 0) (hD : 0 < D) (hC : A * C = -(D • B))
    (hDH : D ≤ H) (hCH : ∀ i j, |C i j| ≤ H) :
    ∃ b : Module.Basis J ℤ L, ∀ j k,
      |(b j : Fin n ⊕ J → ℤ) k| ≤ (Fintype.card J : ℤ) * H := by
  let col (j : J) : Fin n ⊕ J → ℤ :=
    Sum.elim (fun i => C i j) (fun k => if k = j then D else 0)
  have hcol (j : J) : col j ∈ L := by
    apply (hL _).mpr
    funext i
    have hij := congrArg (fun M : Matrix (Fin n) J ℤ => M i j) hC
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hij
    simp [Matrix.mulVec, dotProduct, col, mul_ite, hij, mul_comm D]
  let v (j : J) : L := ⟨col j, hcol j⟩
  let f (j : J) : L →ₗ[ℤ] ℤ := (LinearMap.proj (Sum.inr j)).comp L.subtype
  have diag : ∀ i j, f i (v j) = if i = j then D else 0 := fun _ _ => rfl
  refine hermiteBasisOfCoords hD (hD.le.trans hDH) (v := v) ?_ diag ?_
  · intro j k
    cases k with
    | inl i => exact hCH i j
    | inr l =>
      change |if l = j then D else 0| ≤ H
      split
      · rwa [abs_of_pos hD]
      · simpa using hD.le.trans hDH
  · intro x
    apply pivotExt hL hA
    intro j
    change f j (D • x) = f j (∑ i, f i x • v i)
    simp [map_sum, diag, mul_ite, mul_comm D]

end Q484.Stopping

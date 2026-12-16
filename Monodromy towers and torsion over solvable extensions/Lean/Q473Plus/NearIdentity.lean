import Q473Plus.WordSandwich
namespace Q473Plus
variable {p n : ℕ} [Fact p.Prime]

theorem near_identity_action (M : Matrix (Fin n) (Fin n) ℤ_[p]) :
    ∃ U : (Fin n → ℤ_[p]) ≃+ (Fin n → ℤ_[p]),
    (∀ x, U x = (1 + p • M).mulVec x) ∧ ∀ x, U x - x = p • M.mulVec x := by
  let A := 1 + p • M
  have reduced : (PadicInt.toZMod (p := p)).mapMatrix A = 1 := by
    ext i j
    change PadicInt.toZMod ((1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j + p • M i j) = _
    by_cases h : i = j <;> simp [Matrix.one_apply,h,nsmul_eq_mul]
  have unit : IsUnit A.det := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      RingHom.map_det,reduced,Matrix.det_one]
    exact one_ne_zero
  let U : (Fin n → ℤ_[p]) ≃+ (Fin n → ℤ_[p]) := {
    toFun := A.mulVec
    invFun := A⁻¹.mulVec
    left_inv := fun x => by rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ unit,Matrix.one_mulVec]
    right_inv := fun x => by rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ unit,Matrix.one_mulVec]
    map_add' := fun x y => Matrix.mulVec_add _ _ _ }
  refine ⟨U,fun _ => rfl,fun x => ?_⟩
  change (1 + p • M).mulVec x - x = _
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,add_sub_cancel_left]

theorem near_identity_blocks (X Y Z : Matrix (Fin n) (Fin n) ℤ_[p])
    (D : ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (formula : ∀ x, D x = ((1 + Z * (1 + p • X)).mulVec x.1,
      (1 - Z.transpose * (1 + p • Y)).mulVec x.2)) :
    ∃ U : ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])),
      (∀ x, ∃ y, U x - x = p • y) ∧ (∀ x, D x - x = blockLie Z (U x)) := by
  obtain ⟨a,ha,ea⟩ := near_identity_action X
  obtain ⟨b,hb,eb⟩ := near_identity_action Y
  refine ⟨a.prodCongr b, fun x => ⟨(X.mulVec x.1,Y.mulVec x.2),Prod.ext (ea _) (eb _)⟩,?_⟩
  intro x
  rw [formula]
  apply Prod.ext
  · change (1 + Z * (1 + p • X)).mulVec x.1 - x.1 = Z.mulVec (a x.1)
    rw [ha,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec,add_sub_cancel_left]
  · change (1 - Z.transpose * (1 + p • Y)).mulVec x.2 - x.2 = -Z.transpose.mulVec (b x.2)
    rw [hb,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec]
    abel
end Q473Plus


import Q484.Height.BaerFrame
namespace Q484.JointCrystal
open Q484.Height

variable {A H L : Type} [AddCommGroup A] [AddCommGroup H] [Field L]
  (N : ℕ) (s : H →+ A) (ψ : nPullback N s ≃+ (A × Additive Lˣ))
  (w : killedBy N A → killedBy N (Additive Lˣ))

/-- The homomorphism ψ is read in a fixed rational frame away from its divisor.
Its coefficient depends on the vector in the fibre, hence is unchanged
by translating the base through an N-torsion point. -/
structure CurveRationalFrame where
  bad : Set A
  finite : bad.Finite
  g : A → Lˣ
  coefficient : H → Lˣ
  read : ∀ x : nPullback N s, x.val.1 ∉ bad →
    (ψ x).2.toMul = coefficient x.val.2 * g x.val.1
  ratio : ∀ (a : killedBy N A) (z : A), z ∉ bad → z + a.val ∉ bad →
    (w a).val.toMul = g z / g (z + a.val)

theorem CurveRationalFrame.evaluate [Infinite A] (C : CurveRationalFrame N s ψ w)
    (overBase : ∀ x, (ψ x).1 = nPullbackPr N s x) (a : killedBy N A) :
    ∃ (x : nPullback N s) (g : A → Lˣ) (c : Lˣ),
      (ψ x).2.toMul = c * g x.val.1 ∧
      (ψ (x + (pullbackSection N s a).val)).2.toMul = c * g (x.val.1 + a.val) ∧
      (w a).val.toMul = g x.val.1 / g (x.val.1 + a.val) := by
  obtain ⟨z,hz⟩ := (C.finite.union (C.finite.image (fun y => y - a.val))).exists_notMem
  have h₁ : z ∉ C.bad := fun h => hz (Or.inl h)
  have h₂ : z + a.val ∉ C.bad :=
    fun h => hz (Or.inr ⟨z + a.val,h,add_sub_cancel_right z a.val⟩)
  let x := ψ.symm (z,0)
  have hx : x.val.1 = z := by
    change nPullbackPr N s x = z
    rw [← overBase, show ψ x = (z,0) from ψ.apply_symm_apply _]
  rw [← hx] at h₁ h₂
  refine ⟨x,C.g,C.coefficient x.val.2,C.read x h₁,?_,C.ratio a x.val.1 h₁ h₂⟩
  have h := C.read (x + (pullbackSection N s a).val) h₂
  change _ = C.coefficient (x.val.2 + 0) * C.g (x.val.1 + a.val) at h
  rw [add_zero] at h
  exact h

end Q484.JointCrystal


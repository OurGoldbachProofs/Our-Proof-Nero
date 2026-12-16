import Q473Plus.Exact.LogLimit

namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]

set_option maxHeartbeats 500000 in
theorem expSubgroup (hr : 0 < (expSeries ℚ_[p] A).radius)
    (M : Submodule ℤ_[p] A)
    (small : ∀ x ∈ M, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (left : ∀ x ∈ M, matrixLog hr (exp x) = x)
    (bch : ∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M,
      exp x * exp y = exp (x+y+(p : ℤ_[p]) • z)) :
    ∃ U : Subgroup Aˣ, (∀ g : Aˣ, g ∈ U ↔ ∃ x ∈ M, exp x = g.val) ∧
      ∃ e : U ≃ M, (∀ g, (e g).val = matrixLog hr g.val.val) ∧
        (∀ g, e g⁻¹ = -e g) ∧ (∀ g, e (g^p) = (p : ℤ_[p]) • e g) ∧
        ∀ g h, ∃ z : M, (p : ℤ_[p]) • z = e (g*h) - (e g + e h) := by
  have inv (x : A) (hx : x ∈ M) : exp x * exp (-x) = 1 := by
    rw [← exp_add_of_commute_of_mem_ball (Commute.refl x).neg_right
      (small x hx) (small _ (M.neg_mem hx)),add_neg_cancel,exp_zero]
  let U : Subgroup Aˣ := {
    carrier := {g | ∃ x ∈ M, exp x = g.val}
    one_mem' := ⟨0,M.zero_mem,exp_zero⟩
    mul_mem' := by
      rintro a b ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
      obtain ⟨z,hz,ez⟩ := bch x hx y hy
      exact ⟨_,M.add_mem (M.add_mem hx hy) (M.smul_mem (p : ℤ_[p]) hz),
        ez.symm.trans (congrArg₂ (· * ·) ex ey)⟩
    inv_mem' := by
      rintro a ⟨x,hx,ex⟩
      refine ⟨-x,M.neg_mem hx,?_⟩
      have h := inv x hx
      rw [ex] at h
      exact (a.inv_mul_cancel_left (exp (-x))).symm.trans (by rw [h,mul_one]) }
  have repr (g : U) : ∃ x ∈ M, exp x = g.val.val := g.property
  have back (g : U) : exp (matrixLog hr g.val.val) = g.val.val := by
    obtain ⟨x,hx,he⟩ := repr g
    rw [← he,left x hx]
  let f : U → M := fun g => ⟨matrixLog hr g.val.val,by
    obtain ⟨x,hx,he⟩ := repr g
    rw [← he,left x hx]
    exact hx⟩
  have bij : Function.Bijective f := by
    constructor
    · intro g h eq
      apply Subtype.ext
      apply Units.ext
      exact (back g).symm.trans ((congrArg exp (congrArg Subtype.val eq)).trans (back h))
    · intro x
      let a : Aˣ := ⟨exp x.val,exp (-x.val),inv _ x.property,
        by simpa only [neg_neg] using inv _ (M.neg_mem x.property)⟩
      exact ⟨⟨a,x.val,x.property,rfl⟩,Subtype.ext (left _ x.property)⟩
  let e := Equiv.ofBijective f bij
  have uniq (g : U) (x : M) (eq : exp x.val = g.val.val) : e g = x := by
    apply Subtype.ext
    change matrixLog hr g.val.val = x.val
    rw [← eq,left _ x.property]
  refine ⟨U,fun _ => Iff.rfl,e,fun _ => rfl,?_,?_,?_⟩
  · intro g
    apply uniq
    have h := inv _ (e g).property
    have he : exp (e g).val = g.val.val := back g
    rw [he] at h
    exact (g.val.inv_mul_cancel_left (exp (-(e g).val))).symm.trans (by rw [h,mul_one]; rfl)
  · intro g
    apply uniq
    have eq (n : ℕ) : (n : ℤ_[p]) • (e g).val = (n : ℚ_[p]) • (e g).val := by
      induction n with
      | zero => simp
      | succ n ih => simp only [Nat.cast_succ,add_smul,one_smul,ih]
    change exp ((p : ℤ_[p]) • (e g).val) = g.val.val ^ p
    rw [eq,padicExpPower (small _ (e g).property)]
    exact congrArg (· ^ p) (back g)
  · intro g h
    obtain ⟨z,hz,ez⟩ := bch _ (e g).property _ (e h).property
    refine ⟨⟨z,hz⟩,?_⟩
    rw [eq_sub_iff_add_eq,add_comm]
    apply Eq.symm
    apply uniq
    change exp ((e g).val + (e h).val + (p : ℤ_[p]) • z) = g.val.val * h.val.val
    rw [← ez]
    exact congrArg₂ (· * ·) (back g) (back h)

end Q473Plus.Exact


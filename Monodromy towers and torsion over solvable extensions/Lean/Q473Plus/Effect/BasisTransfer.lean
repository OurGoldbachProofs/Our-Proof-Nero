import Q473Plus.Effect.BasisExistence

namespace Q473Plus.Effect.BasisCertificate

open Matrix FiniteReduction

variable {r a : ℕ} [NeZero a]
    {s : Finset (Fin r → ZMod a)} {B C : Matrix (Fin r) (Fin r) ℤ}

theorem image_iff (h : Valid s B C) (x : Fin r → ℤ) :
    reduce a (AddEquiv.refl _) x ∈ s ↔ ∃ y, B *ᵥ y = x := by
  rw [h.2.2, mod_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, cancel_scale (a := a) ?_⟩
    rw [← Matrix.mulVec_smul, hy, mulVec_mulVec, h.1, smul_mulVec, one_mulVec]
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [mulVec_mulVec, h.2.1, smul_mulVec, one_mulVec]⟩

theorem basis_inj (h : Valid s B C) : Function.Injective B.mulVec := by
  intro x y hxy
  apply cancel_scale (a := a)
  have h' := congrArg C.mulVec hxy
  simpa only [mulVec_mulVec, h.2.1, smul_mulVec, one_mulVec] using h'

def conjugate (a d : ℕ) (B C T : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => (C * T * B) i j / ((a : ℤ) * d)

theorem conjugate_spec (h : Valid s B C) {d : ℕ} (hd : 0 < d)
    (T : Matrix (Fin r) (Fin r) ℤ)
    (stable : ∀ x, reduce a (AddEquiv.refl _) x ∈ s →
      ∃ y, reduce a (AddEquiv.refl _) y ∈ s ∧ T *ᵥ x = d • y) :
    T * B = d • (B * conjugate a d B C T) := by
  ext i j
  let e : Fin r → ℤ := Pi.single j 1
  obtain ⟨y, hy, he⟩ := stable (B *ᵥ e) ((image_iff h _).mpr ⟨e, rfl⟩)
  obtain ⟨z, rfl⟩ := (image_iff h y).mp hy
  have hcol : (C * T * B) *ᵥ e = ((a : ℤ) * d) • z := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, he, Matrix.mulVec_smul, mulVec_mulVec,
      h.2.1, smul_mulVec, one_mulVec, mul_comm (a : ℤ), mul_smul, natCast_zsmul, natCast_zsmul]
  have hz : (conjugate a d B C T) *ᵥ e = z := by
    ext k
    have hk := congrFun hcol k
    simp only [e, Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    change (C * T * B) k j / ((a : ℤ) * d) = z k
    have hn : (a : ℤ) * d ≠ 0 := mul_ne_zero
      (by exact_mod_cast NeZero.ne a) (by exact_mod_cast hd.ne')
    rw [hk, Int.mul_ediv_cancel_left _ hn]
  have hfinal : (T * B) *ᵥ e = (d • (B * conjugate a d B C T)) *ᵥ e := by
    rw [← mulVec_mulVec, he, smul_mulVec, ← mulVec_mulVec, hz]
  simpa only [e, Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hfinal i

end Q473Plus.Effect.BasisCertificate

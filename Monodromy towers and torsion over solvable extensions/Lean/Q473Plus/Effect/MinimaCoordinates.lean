import Q473Plus.Effect.RankCover

namespace Q473Plus.Effect.RankTables

open Matrix

variable {r k a : ℕ} {L R : Type*} [AddCommGroup L] [Ring R] [Module R L]

def numerator (P : Matrix (Fin r) (Fin r) ℤ) := P.det.sign • P.adjugate

theorem scaled_coordinates (b : Fin k → R) (E : L ≃+ (Fin r → ℤ))
    (P : Matrix (Fin r) (Fin r) ℤ) (hd : P.det.natAbs = a + 1)
    (A : Actions k r) (hA : ∀ i x, E (b i • x) = A i *ᵥ E x) :
    ∃ j : L →+ (Fin r → ℤ), Function.Injective j ∧
      (∀ z, (a + 1) • z ∈ j.range) ∧
      ∀ i x, (numerator P * A i * P) *ᵥ j x = (a + 1) • j (b i • x) := by
  have left : numerator P * P = (a + 1) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    rw [numerator, smul_mul_assoc, Matrix.adjugate_mul, ← mul_smul, Int.sign_mul_self,
      natCast_zsmul, hd]
  have right : P * numerator P = (a + 1) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    rw [numerator, mul_smul_comm, Matrix.mul_adjugate, ← mul_smul, Int.sign_mul_self,
      natCast_zsmul, hd]
  let j := (Matrix.toLin' (numerator P)).toAddMonoidHom.comp E.toAddMonoidHom
  refine ⟨j, ?_, ?_, ?_⟩
  · intro x y h
    change numerator P *ᵥ E x = numerator P *ᵥ E y at h
    have he := congrArg (fun w => P *ᵥ w) h
    simp only [mulVec_mulVec, right, smul_mulVec, one_mulVec] at he
    exact E.injective (BasisCertificate.cancel_scale he)
  · intro z
    refine ⟨E.symm (P *ᵥ z), ?_⟩
    change numerator P *ᵥ E (E.symm (P *ᵥ z)) = _
    rw [E.apply_symm_apply, mulVec_mulVec, left, smul_mulVec, one_mulVec]
  · intro i x
    change (numerator P * A i * P) *ᵥ (numerator P *ᵥ E x) =
      (a + 1) • (numerator P *ᵥ E (b i • x))
    rw [mulVec_mulVec, Matrix.mul_assoc (numerator P * A i), right, mul_smul_comm,
      mul_one, smul_mulVec, hA, mulVec_mulVec]

theorem minima_of_basis (b : Fin k → R) (E : L ≃+ (Fin r → ℤ))
    (P : Matrix (Fin r) (Fin r) ℤ) (hd : P.det.natAbs = a + 1)
    (A : Actions k r) (hA : ∀ i x, E (b i • x) = A i *ᵥ E x)
    (M : ℕ) (μ : ℕ → ℝ) (positive : ∀ i < r, 0 < μ i)
    (mono : Monotone μ) (small : ∀ i, i + 1 < r → μ (i + 1) ≤ M * μ i)
    (volume product : ℝ) (hv : 0 < volume)
    (minkowski : product ≤ (r : ℝ) ^ r * volume)
    (index : (↑(a + 1 : ℕ) : ℝ) * volume ≤ product)
    (cramer : ∀ i u v, |((numerator P * A i * P) u v : ℝ) / (↑(a + 1 : ℕ) : ℝ)| *
      (volume * μ u.val) ≤ (M : ℝ) * μ v.val * product) :
    Nonempty (MinimaData b M r L) := by
  obtain ⟨j, inj, contains, compat⟩ := scaled_coordinates b E P hd A hA
  exact ⟨⟨μ, positive, mono, small, a, volume, product, hv, minkowski, index,
    fun i => (numerator P * A i.1 * P) i.2.1 i.2.2,
    fun i => cramer i.1 i.2.1 i.2.2, j, inj, contains, compat⟩⟩

end Q473Plus.Effect.RankTables

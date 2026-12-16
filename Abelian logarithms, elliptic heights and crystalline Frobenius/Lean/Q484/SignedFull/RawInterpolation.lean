import Q484.SignedFull.RawPair

namespace Q484.Signed
open Module
open scoped Matrix

theorem raw_interpolation {K L W ι : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module L W] [Fintype ι] [DecidableEq ι]
    (q : ι → L) (H : Sym2 ι → L) (m : L) (ω η reg : W) (pair : W →ₗ[L] W →ₗ[L] L)
    (hω : pair ω ω = 0)
    (raw : ∀ c : K, c = 0 ∨ c = 1 → pair reg (η + algebraMap K L c • ω) =
      ((-2 : L) • ((Matrix.of fun i j => H s(i,j)) +
        algebraMap K L c • Matrix.vecMulVec q q)).det / m^2 /
          pair ω (η + algebraMap K L c • ω) ^ (Fintype.card ι - 1)) :
    ∀ c : K, pair reg (η + algebraMap K L c • ω) =
      ((-2 : L) • ((Matrix.of fun i j => H s(i,j)) +
        algebraMap K L c • Matrix.vecMulVec q q)).det / m^2 /
          pair ω (η + algebraMap K L c • ω) ^ (Fintype.card ι - 1) := by
  intro c
  have h₀ := raw 0 (Or.inl rfl)
  have h₁ := raw 1 (Or.inr rfl)
  simp only [map_add, map_smul, smul_eq_mul, hω, mul_zero, add_zero, Matrix.det_smul,
    Q484.Height.pencil_det, map_zero, map_one, div_eq_mul_inv] at h₀ h₁ ⊢
  linear_combination (1 - algebraMap K L c) * h₀ + algebraMap K L c * h₁

end Q484.Signed

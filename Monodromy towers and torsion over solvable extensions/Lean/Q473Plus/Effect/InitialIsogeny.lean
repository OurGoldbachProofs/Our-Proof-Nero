import Q473Plus.Effect.CornerTransport

namespace Q473Plus.Effect.CornerTransport

open Matrix Isogeny

variable {R : Type*} [Ring R] {r : ℕ} {e f : R}
variable (E : Coordinates e r) (F : Coordinates f r)

def inCoordinates (x : R) : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) where
  toFun v := F.encode (x * E.decode v)
  map_add' v w := by rw [map_add, mul_add, map_add]
  map_smul' a v := by
    change F.encode (x * E.decode (a • v)) = a • F.encode (x * E.decode v)
    rw [map_zsmul, mul_smul_comm, map_zsmul]

theorem matrix_right (x : R) (b : R) :
    (inCoordinates E F x).toMatrix' * E.action b =
      F.action b * (inCoordinates E F x).toMatrix' := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  change F.encode (x * E.decode (E.action b *ᵥ v)) = F.action b *ᵥ F.encode (x * E.decode v)
  rw [E.right, ← mul_assoc, encode_right]

theorem matrix_product (x y : R) (a : ℕ) (hx : f * x * e = x) (hyx : y * x = a • e) :
    (inCoordinates F E y).toMatrix' * (inCoordinates E F x).toMatrix' =
      a • (1 : Matrix (Fin r) (Fin r) ℤ) := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec, smul_mulVec, one_mulVec]
  change E.encode (y * F.decode (F.encode (x * E.decode v))) = a • v
  have hfix : f * (x * E.decode v) = x * E.decode v := by
    calc
      _ = (f * x * e) * E.decode v := by rw [mul_assoc (f * x), fixed, mul_assoc]
      _ = _ := by rw [hx]
  rw [F.project, hfix, ← mul_assoc, hyx, smul_mul_assoc, fixed, map_nsmul, E.roundtrip]

theorem initial_witness {m : ℕ} (T : Fin m → Matrix (Fin r) (Fin r) ℤ)
    (span : ∀ X : Matrix (Fin r) (Fin r) ℤ, (∀ i, X * E.action i = F.action i * X) →
      ∃ v, ∃ c : ℤ, c ≠ 0 ∧ linearCombination T v = c • X)
    (x y : R) (a : ℕ) (ha : 0 < a) (hx : f * x * e = x) (hyx : y * x = a • e) :
    ∃ v, (linearCombination T v).det ≠ 0 := by
  obtain ⟨v, c, hc, hv⟩ := span _ (matrix_right E F x)
  refine ⟨v, ?_⟩
  rw [hv, Matrix.det_smul]
  apply mul_ne_zero (pow_ne_zero _ hc)
  intro h
  have hd := congrArg Matrix.det (matrix_product E F x y a hx hyx)
  rw [Matrix.det_mul, h, mul_zero, ← Nat.cast_smul_eq_nsmul ℤ, Matrix.det_smul,
    Matrix.det_one, mul_one] at hd
  exact (ne_of_gt (by positivity)) hd.symm

end Q473Plus.Effect.CornerTransport

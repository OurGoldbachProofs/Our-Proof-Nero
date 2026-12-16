import Q473Plus.Surface.BlockSymplectic

namespace Q473Plus.Surface
open Matrix

variable (I R : Type*) [Fintype I] [DecidableEq I] [CommRing R]

def matrixInverseTranspose : Matrix.GeneralLinearGroup I R ≃* Matrix.GeneralLinearGroup I R where
  toFun g := ⟨(g⁻¹).valᵀ,g.valᵀ,by rw [← transpose_mul,Units.mul_inv,transpose_one],
    by rw [← transpose_mul,Units.inv_mul,transpose_one]⟩
  invFun g := ⟨(g⁻¹).valᵀ,g.valᵀ,by rw [← transpose_mul,Units.mul_inv,transpose_one],
    by rw [← transpose_mul,Units.inv_mul,transpose_one]⟩
  left_inv g := Units.ext (transpose_transpose g.val)
  right_inv g := Units.ext (transpose_transpose g.val)
  map_mul' g h := by
    apply Units.ext
    change (↑((g*h)⁻¹) : Matrix I I R)ᵀ = (g⁻¹).valᵀ * (h⁻¹).valᵀ
    rw [_root_.mul_inv_rev,Units.val_mul,transpose_mul]

theorem matrixInverseTranspose_continuous [TopologicalSpace R] : Continuous (matrixInverseTranspose I R) := by
  apply Units.continuous_iff.mpr
  exact ⟨Units.continuous_coe_inv.matrix_transpose,Units.continuous_val.matrix_transpose⟩

theorem matrixInverseTranspose_involutive : Function.Involutive (matrixInverseTranspose I R) :=
  fun g => Units.ext (transpose_transpose g.val)

variable {R} {n : ℕ}

theorem block_reverse_pair (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) R)
    (a : Rˣ) (ha : g.valᵀ * J (Fin n) R * g.val = a.val • J (Fin n) R) :
    g.val * J (Fin n) R * g.valᵀ = a.val • J (Fin n) R := by
  let B := J (Fin n) R
  have bb : B*B = -1 := J_squared _ _
  change g.valᵀ * B * g.val = a.val • B at ha
  have h : g.val * B * g.valᵀ * B = -(a.val • (1 : Matrix _ _ R)) := by
    calc
      _ = g.val * B * (g.valᵀ * B * g.val) * (g⁻¹).val := by
        simp only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
      _ = _ := by
        rw [ha,Matrix.mul_smul,Matrix.mul_assoc,bb,Matrix.mul_neg,Matrix.mul_one,
          Matrix.smul_mul,Matrix.neg_mul,Units.mul_inv,smul_neg]
  have e := congrArg (fun M => -(M * B)) h
  change -(g.val * B * g.valᵀ * B * B) =
    -(-(a.val • (1 : Matrix _ _ R)) * B) at e
  rw [Matrix.mul_assoc _ B B,bb,Matrix.mul_neg,Matrix.mul_one,neg_neg,Matrix.neg_mul,
    neg_neg,Matrix.smul_mul,Matrix.one_mul] at e
  exact e

theorem matrixInverseTranspose_mem_blockGSp (g : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) R) :
    matrixInverseTranspose _ R g ∈ blockGSp R n ↔ g ∈ blockGSp R n := by
  have keep (x : Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) R) (hx : x ∈ blockGSp R n) :
      matrixInverseTranspose _ R x ∈ blockGSp R n := by
    obtain ⟨a,ha⟩ := (blockGSp R n).inv_mem hx
    refine ⟨a,?_⟩
    change ((x⁻¹).valᵀ)ᵀ * J (Fin n) R * (x⁻¹).valᵀ = _
    rw [transpose_transpose]
    exact block_reverse_pair x⁻¹ a ha
  refine ⟨fun h => ?_,keep g⟩
  have k := keep _ h
  rwa [matrixInverseTranspose_involutive _ R g] at k

end Q473Plus.Surface


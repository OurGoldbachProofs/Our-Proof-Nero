import Mathlib

namespace Q473Plus.Surface
open Matrix
variable (R : Type*) [CommRing R] (n : ℕ)

def blockGSp : Subgroup (Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) R) where
  carrier := {g | ∃ μ : Rˣ, g.valᵀ * J (Fin n) R * g.val = μ.val • J (Fin n) R}
  one_mem' := ⟨1,by simp⟩
  mul_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a*b,?_⟩
    rw [Units.val_mul,Units.val_mul,transpose_mul]
    calc
      _ = h.valᵀ * (g.valᵀ * J (Fin n) R * g.val) * h.val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha,Matrix.mul_smul,Matrix.smul_mul,hb,smul_smul]
  inv_mem' := by
    rintro g ⟨a,ha⟩
    refine ⟨a⁻¹,?_⟩
    have h := congrArg (fun M => (g⁻¹).valᵀ * M * (g⁻¹).val) ha
    rw [Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← transpose_mul,Units.mul_inv,transpose_one,Matrix.one_mul,Matrix.mul_assoc,
      Units.mul_inv,Matrix.mul_one] at h
    conv_rhs => rw [h,smul_smul,Units.inv_mul,one_smul]

def blockDiagonal : Matrix.GeneralLinearGroup (Fin n) R →*
    Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) R where
  toFun g := ⟨fromBlocks g.val 0 0 (g⁻¹).valᵀ,fromBlocks (g⁻¹).val 0 0 g.valᵀ,
    by simp [fromBlocks_multiply,← transpose_mul,fromBlocks_one],
    by simp [fromBlocks_multiply,← transpose_mul,fromBlocks_one]⟩
  map_one' := by apply Units.ext; simp [fromBlocks_one]
  map_mul' g h := by
    apply Units.ext
    simp [fromBlocks_multiply,transpose_mul]

theorem blockDiagonal_preserves (g : Matrix.GeneralLinearGroup (Fin n) R) :
    (blockDiagonal R n g).valᵀ * J (Fin n) R * (blockDiagonal R n g).val = J (Fin n) R := by
  change (fromBlocks g.val 0 0 (g⁻¹).valᵀ)ᵀ * J (Fin n) R *
    fromBlocks g.val 0 0 (g⁻¹).valᵀ = _
  simp [J,fromBlocks_transpose,fromBlocks_multiply,← transpose_mul]

def blockSimilitude : Matrix.GeneralLinearGroup (Fin n) R →* blockGSp R n :=
  (blockDiagonal R n).codRestrict _ fun g =>
    ⟨1,by rw [blockDiagonal_preserves,Units.val_one,one_smul]⟩

theorem blockDiagonal_continuous [TopologicalSpace R] : Continuous (blockDiagonal R n) := by
  have c : Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) R => (blockDiagonal R n g).val) := by
    apply continuous_matrix
    rintro (i|i) (j|j)
    · exact Units.continuous_val.matrix_elem i j
    · exact continuous_const
    · exact continuous_const
    · exact Units.continuous_coe_inv.matrix_elem j i
  apply Units.continuous_iff.mpr
  refine ⟨c,?_⟩
  apply continuous_matrix
  rintro (i|i) (j|j)
  · exact Units.continuous_coe_inv.matrix_elem i j
  · exact continuous_const
  · exact continuous_const
  · exact Units.continuous_val.matrix_elem j i

theorem blockSimilitude_continuous [TopologicalSpace R] : Continuous (blockSimilitude R n) :=
  (blockDiagonal_continuous R n).subtype_mk _

end Q473Plus.Surface




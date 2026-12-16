import Mathlib

namespace Q484.Crystal

open Matrix

variable {K : Type*} [Field K]

-- Lines 3055–56 and 3137. The fixed determinant is the scalar x.
theorem readingMarked (F B : Matrix (Fin 2) (Fin 2) K)
    (n : K) (hn : n ≠ 0) (hF : F.det ≠ 0) (hB : B.det = 1)
    (l : Fin 2 → K) :
    (n * F.det)⁻¹ • (-((F * B).adjugate *ᵥ ((-n) • ((F * B) *ᵥ l)))) = l := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.det_mul, hB, mul_one,
    neg_smul, neg_neg, smul_smul n F.det l, inv_smul_smul₀ (mul_ne_zero hn hF)]

theorem readingCentral (n x g : K) (hn : n ≠ 0) (hx : x ≠ 0) :
    -(x * (-n * g)) / (n * x) = g := by
  apply (div_eq_iff (mul_ne_zero hn hx)).2
  ring

theorem readingFrame (F B : Matrix (Fin 2) (Fin 2) K) (hF : F.det ≠ 0) :
    F⁻¹ * (F * B) = B := by
  rw [← mul_assoc, Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hF), one_mul]

-- Evaluation of the displayed expression in lines 3135–39 on Y.
theorem readingEvaluation {ι κ : Type*}
    (F B : Matrix (Fin 2) (Fin 2) K) (n : K)
    (hn : n ≠ 0) (hF : F.det ≠ 0) (hB : B.det = 1)
    (l : ι → Fin 2 → K) (g : κ → K) (h : ℕ)
    (f : (ι → Fin 2 → K) → (κ → K) → Matrix (Fin 2) (Fin 2) K → K) :
    F.det ^ h * f
      (fun i => (n * F.det)⁻¹ •
        (-((F * B).adjugate *ᵥ ((-n) • ((F * B) *ᵥ l i)))))
      (fun j => -(F.det * (-n * g j)) / (n * F.det))
      (F⁻¹ * (F * B)) = F.det ^ h * f l g B := by
  have central : (fun j => -(F.det * (-n * g j)) / (n * F.det)) = g :=
    funext fun j => readingCentral n F.det (g j) hn hF
  rw [central, readingFrame F B hF]
  simp only [readingMarked F B n hn hF hB]

-- Lines 3178–82. No finiteness assumption is needed for evaluation.
theorem readingManyFrames {ι : Type*} (F : Matrix (Fin 2) (Fin 2) K)
    (hF : F.det ≠ 0) (B : ι → Matrix (Fin 2) (Fin 2) K)
    (f : (ι → Matrix (Fin 2) (Fin 2) K) → K) (h : ℕ) :
    F.det ^ h * f (fun i => F⁻¹ * (F * B i)) = F.det ^ h * f B := by
  have eq : (fun i => F⁻¹ * (F * B i)) = B :=
    funext fun i => readingFrame F (B i) hF
  rw [eq]

end Q484.Crystal

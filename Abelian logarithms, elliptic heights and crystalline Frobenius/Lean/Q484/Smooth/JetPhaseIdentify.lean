import Q484.Smooth.JetPolynomial
import Q484.Smooth.LabelAction

namespace Q484.Smooth
open Q484.Compression

theorem jetPhaseIdentify {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype F] [DecidableEq F] (full : Finset σ) (m J : ℕ)
    (q : F → ℂ × (σ → ℂ))
    (M : F → Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ)
    (lam : RetainedBox full m J → F → ℂ)
    (hl : ∀ a f, lam a f = Complex.exp (q f).1)
    (hm : ∀ f, M f = retainedMatrix full m J (polyMul (phaseLinear (q f).2))) :
    Matrix.blockDiagonal (fun f => Matrix.diagonal (fun a => lam a f) *
      jetSeries (J + full.card * (m-1)) (M f)) =
    Matrix.blockDiagonal (fun f => phaseAction full m J (q f)) := by
  apply congrArg Matrix.blockDiagonal
  funext f
  have he : Matrix.diagonal (fun a => lam a f) =
      Complex.exp (q f).1 • (1 : Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ) := by
    ext a b
    by_cases h : a = b <;> simp [Matrix.diagonal_apply, Matrix.one_apply, h, hl]
  rw [he, hm f, jetPolynomial, Matrix.smul_mul, Matrix.one_mul]
  simp [phaseAction]

end Q484.Smooth

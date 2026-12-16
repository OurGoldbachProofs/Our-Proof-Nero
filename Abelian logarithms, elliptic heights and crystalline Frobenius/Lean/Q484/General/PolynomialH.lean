import Q484.Readout.JetBridge
import Q484.Criterion.Adjugate

namespace Q484.General
open Matrix MvPolynomial Q484.Readout Q484.Criterion
noncomputable section
variable {ι κ F L : Type} [Fintype κ] [DecidableEq κ] [Field F] [Field L]

def polynomialH (k : ℕ) (K : Matrix κ κ (MvPolynomial ι F)) (e : κ → F)
    (f : MvPolynomial ι F) (a : ι → F) (w : Fin k → κ) : MvPolynomial ι F :=
  K.det ^ k * (∏ i, C (e (w i))) - f * C ((eval a f)⁻¹) *
    ∏ i, (K.adjugate *ᵥ (fun j => C (((K.map (eval a)) *ᵥ e) j))) (w i)

private theorem map_anchor (σ : F →+* L) (a : ι → F) (f : MvPolynomial ι F) :
    σ (eval a f) = eval₂Hom σ (σ ∘ a) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, eval_X, eval₂Hom_X', hf, Function.comp_apply]

variable (k : ℕ) (K : Matrix κ κ (MvPolynomial ι F)) (e : κ → F)
  (f : MvPolynomial ι F) (a : ι → F)

theorem polynomialH_eval (σ : F →+* L) (z : ι → L) :
    (fun w => eval₂Hom σ z (polynomialH k K e f a w)) =
      polyH k (pureCoordinates k) (K.map (eval₂Hom σ z))
        (K.map (eval₂Hom σ (σ ∘ a))) (σ ∘ e)
        (eval₂Hom σ z f) (eval₂Hom σ (σ ∘ a) f) := by
  have hadj : K.adjugate.map (eval₂Hom σ z) = (K.map (eval₂Hom σ z)).adjugate :=
    (eval₂Hom σ z).map_adjugate K
  have hdet : eval₂Hom σ z K.det = (K.map (eval₂Hom σ z)).det :=
    (eval₂Hom σ z).map_det K
  funext w
  unfold polynomialH polyH
  rw [← hadj]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pureCoordinates, map_sub,
    map_prod, map_mul, map_pow, eval₂Hom_C, map_inv₀, map_anchor, div_eq_mul_inv,
    Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply, Function.comp_apply, hdet]

theorem polynomialH_true (σ : F →+* L) (z : ι → L)
    (hdet : (K.map (eval₂Hom σ z)).det = 1) (hf : eval₂Hom σ z f = 0) :
    (fun w => eval₂Hom σ z (polynomialH k K e f a w)) =
      pureCoordinates k (σ ∘ e) := by
  rw [polynomialH_eval]
  exact polyH_true _ _ _ _ _ _ _ hdet hf

def polynomialSample (σ : F →+* ℂ) (D : Matrix κ κ ℂ) (z : ι → ℂ) :=
  pureCoordinates k (D *ᵥ ((K.map (eval₂Hom σ z)) *ᵥ (σ ∘ e)))

theorem polynomialH_complex (σ : F →+* ℂ) (D : Matrix κ κ ℂ) (z : ι → ℂ) :
    tensorAction k (D * K.map (eval₂Hom σ z))
      (fun w => eval₂Hom σ z (polynomialH k K e f a w)) =
      (K.map (eval₂Hom σ z)).det ^ k •
        (polynomialSample k K e σ D z -
          (eval₂Hom σ z f / eval₂Hom σ (σ ∘ a) f) • polynomialSample k K e σ D (σ ∘ a)) := by
  rw [polynomialH_eval]
  exact polyH_transformed k (pureCoordinates k) D (K.map (eval₂Hom σ z))
    (K.map (eval₂Hom σ (σ ∘ a))) (σ ∘ e) _ _
    (tensorAction k (D * K.map (eval₂Hom σ z))).toLinearMap
    (pureCoordinates_smul k) (tensorAction_mul_pure k _ _)

private theorem complex_eval (σ : F →+* ℂ) (z : ι → ℂ) (g : MvPolynomial ι F) :
    eval₂Hom σ z g = aeval z (MvPolynomial.map σ g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, eval₂Hom_X', hf, map_X, aeval_X]

theorem polynomialH_grid {I : Type} (σ : F →+* ℂ) (D : Matrix κ κ ℂ)
    (nodes : I → ι → ℂ) (base : I) (hb : nodes base = σ ∘ a) (i : I) :
    tensorAction k (D * K.map (eval₂Hom σ (nodes i)))
      (fun w => eval₂Hom σ (nodes i) (polynomialH k K e f a w)) =
      (K.map (eval₂Hom σ (nodes i))).det ^ k •
        (polynomialSample k K e σ D (nodes i) -
          (aeval (nodes i) (MvPolynomial.map σ f) / aeval (nodes base) (MvPolynomial.map σ f)) •
            polynomialSample k K e σ D (nodes base)) := by
  rw [polynomialH_complex, hb, complex_eval σ (nodes i) f, complex_eval σ (σ ∘ a) f]

theorem polynomialH_kernel (σ : F →+* ℂ) (D : Matrix κ κ ℂ) (z : ι → ℂ)
    (Φ : ((Fin k → κ) → ℂ) →L[ℂ] ℂ) (c : ℂ)
    (ha : eval₂Hom σ (σ ∘ a) f ≠ 0)
    (read : ∀ x, Φ (polynomialSample k K e σ D x) = c * eval₂Hom σ x f) :
    tensorAction k (D * K.map (eval₂Hom σ z))
      (fun w => eval₂Hom σ z (polynomialH k K e f a w)) ∈ LinearMap.ker Φ.toLinearMap := by
  rw [polynomialH_complex, LinearMap.mem_ker]
  change Φ _ = 0
  simp only [map_smul, map_sub, read, smul_eq_mul]
  field_simp
  <;> ring

end
end Q484.General

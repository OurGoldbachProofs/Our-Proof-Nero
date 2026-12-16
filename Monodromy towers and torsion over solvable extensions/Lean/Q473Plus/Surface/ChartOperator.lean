import Q473Plus.Surface.DualFrame
import Q473Plus.Surface.OpenImage

namespace Q473Plus.Surface
open Matrix
variable {p : ℕ} [Fact p.Prime]

theorem surface_operator_ext {A B : SurfaceEnd p}
    (h : ∀ X, A (rationalVector p X) = B (rationalVector p X)) : A = B := by
  have eq : A.toLinearMap = B.toLinearMap := by
    apply (Pi.basisFun ℚ_[p] (Fin 4)).ext
    intro i
    have u : rationalVector p (Pi.single i 1) = Pi.basisFun ℚ_[p] (Fin 4) i := by
      ext j
      by_cases e : j = i <;> simp [rationalVector,Pi.single_apply,e]
    rw [← u]
    exact h _
  exact ContinuousLinearMap.ext fun X => DFunLike.congr_fun eq X

noncomputable def chartOperator (F : (SurfaceEnd p)ˣ)
    (N : Module.End ℤ_[p] (Fin 4 → ℤ_[p])) : SurfaceEnd p :=
  F.val * rationalOperator p (Matrix.toLin'.symm N) * (F⁻¹).val

theorem chartOperator_eq {D t v w : ℤ_[p]}
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D t v w)
    (F : (SurfaceEnd p)ˣ) (hf : ∀ X, F.val (rationalVector p X) = rationalVector p (E X).val)
    (N : Module.End ℤ_[p] (Fin 4 → ℤ_[p])) (M : Matrix (Fin 4) (Fin 4) ℤ_[p])
    (h : ∀ X, M *ᵥ (E X).val = (E (N X)).val) :
    chartOperator F N = rationalOperator p M := by
  have eq : F.val * rationalOperator p (Matrix.toLin'.symm N) = rationalOperator p M * F.val := by
    apply surface_operator_ext
    intro X
    change F.val (rationalOperator p (Matrix.toLin'.symm N) (rationalVector p X)) =
      rationalOperator p M (F.val (rationalVector p X))
    rw [rationalOperator_apply,hf,hf,rationalOperator_apply,h,← Matrix.toLin'_apply,
      LinearEquiv.apply_symm_apply]
  rw [chartOperator,eq,mul_assoc,Units.mul_inv,mul_one]

set_option maxHeartbeats 1100000 in
theorem chartOperator_lift (D c a b v w e f q : ℤ_[p]) (L j : ℕ)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1) (hc : c ∣ (p : ℤ_[p])^L)
    (F : (SurfaceEnd p)ˣ)
    (hF : ∀ X, F.val (rationalVector p X) = rationalVector p
      (symplecticBasis D ((p : ℤ_[p])^L) v w e f q (pow_ne_zero L (NeZero.ne _)) he hf hq X).val)
    (N : Module.End ℤ_[p] (Fin 4 → ℤ_[p])) (hN : standardSimLie N) :
    ∃ M ∈ scaledF D ((p : ℤ_[p])^L) c a b p j, ∃ s : ℤ_[p],
      chartOperator F ((p : ℤ_[p])^(j+6*L) • N) =
      rationalOperator p M + ((p : ℤ_[p])^j*s) • (1 : SurfaceEnd p) := by
  obtain ⟨M,hM,s,eq⟩ := scaled_similitude_lift D c a b (p : ℤ_[p]) v w e f q L j j
    (by omega) (NeZero.ne _) he hf hq hc N hN
  refine ⟨M,hM,s,?_⟩
  rw [chartOperator_eq (symplecticBasis D ((p : ℤ_[p])^L) v w e f q
    (pow_ne_zero L (NeZero.ne _)) he hf hq) F hF ((p : ℤ_[p])^(j+6*L) • N)
    (M + ((p : ℤ_[p])^j*s) • (1 : Matrix (Fin 4) (Fin 4) ℤ_[p])) eq,
    map_add,map_smul,rationalOperator_one]

end Q473Plus.Surface


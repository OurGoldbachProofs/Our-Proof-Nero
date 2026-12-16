import Q484.CompareFull.ModelTensorBound
import Q484.OneEquation.GridInteger

namespace Q484.Mixed
open Filter MvPolynomial Q484.OneEquation
open scoped Matrix Classical
set_option maxHeartbeats 2000000
variable {L Vars : Type} [Field L] [Algebra L ℂ] [Fintype Vars] {k d : ℕ}

private theorem nodeFamilyBound {I : Type} [Fintype I]
    (f : I → MvPolynomial Vars ℂ) (B : ℕ) :
    ∃ a : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : Vars → ℂ, ‖z‖ ≤ (m:ℝ)^B →
      ∀ i, ‖eval z (f i)‖ ≤ (m:ℝ)^a := by
  choose e he using fun i => polynomialBound (f i) (RingHom.id ℂ) B
  refine ⟨Finset.univ.sup e, ?_⟩
  filter_upwards [eventually_all.mpr he, eventually_ge_atTop 1] with m hm hm₁
  intro z hz i
  exact (hm i z hz).trans (pow_le_pow_right₀ (by exact_mod_cast hm₁)
    (Finset.le_sup (f := e) (Finset.mem_univ i)))

private theorem nodeEvalMap (z : Vars → ℂ) (f : MvPolynomial Vars L) :
    eval z (MvPolynomial.map (algebraMap L ℂ) f) = eval₂Hom (algebraMap L ℂ) z f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,map_X,eval_X,eval₂Hom_X',hf]

private theorem nodeMatrixBound (D : Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) (MvPolynomial Vars L)) (B : ℕ) :
    ∃ a : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : Vars → ℂ, ‖z‖ ≤ (m:ℝ)^B →
      let U := A.map (eval₂Hom (algebraMap L ℂ) z)
      (∀ i j, ‖(D * U) i j‖ ≤ (m:ℝ)^a) ∧ (∀ i j, ‖(U * D) i j‖ ≤ (m:ℝ)^a) := by
  let P := A.map (MvPolynomial.map (algebraMap L ℂ))
  let D₀ := D.map (MvPolynomial.C : ℂ →+* MvPolynomial Vars ℂ)
  obtain ⟨a,ha⟩ := nodeFamilyBound (fun i : Fin d × Fin d => (D₀ * P) i.1 i.2) B
  obtain ⟨b,hb⟩ := nodeFamilyBound (fun i : Fin d × Fin d => (P * D₀) i.1 i.2) B
  refine ⟨max a b, ?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 1] with m hu hv hm
  intro z hz U
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · intro i j
    apply le_trans _ (pow_le_pow_right₀ hm₁ (le_max_left a b))
    simpa only [D₀,P,U,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul,eval_C,nodeEvalMap]
      using hu z hz (i,j)
  · intro i j
    apply le_trans _ (pow_le_pow_right₀ hm₁ (le_max_right a b))
    simpa only [D₀,P,U,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul,eval_C,nodeEvalMap]
      using hv z hz (i,j)

private theorem nodeAdjugate (A : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
    (z : Vars → ℂ) (hdet : (A.map (eval₂Hom (algebraMap L ℂ) z)).det = 1) :
    A.map (eval₂Hom (algebraMap L ℂ) z) * A.adjugate.map (eval₂Hom (algebraMap L ℂ) z) = 1 := by
  let φ := eval₂Hom (algebraMap L ℂ) z
  have eq : φ A.det = 1 := (φ.map_det A).trans hdet
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) (MvPolynomial Vars L) => M.map φ)
    (Matrix.mul_adjugate A)
  ext i j
  have he := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) h
  change (A.map φ * A.adjugate.map φ) i j = _
  simpa only [Matrix.map_apply, Matrix.mul_apply,map_sum,map_mul,Matrix.smul_apply,
    smul_eq_mul,eq,one_mul,Matrix.one_apply,apply_ite φ,map_one,map_zero] using he

theorem divisionNodePower (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
    (tangent : Matrix (Fin d) (Fin d) ℂ) (hD : tangent.det ≠ 0)
    (hdet : ∀ z : Vars → ℂ, (matrix.map (eval₂Hom (algebraMap L ℂ) z)).det = 1)
    (gridPower : ℕ) :
    ∃ power : ℕ, ∀ᶠ m : ℕ in atTop, ∀ x : Vars → ℤ, (∀ a, (x a).natAbs ≤ m^gridPower) →
      let M := fun _ : Fin k =>
        (tangent * matrix.map (eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))))ᵀ
      ∃ V : Fin k → Matrix (Fin d) (Fin d) ℂ,
        (∀ t, V t * M t = 1) ∧
        (∀ j, ‖algebraMap L ℂ (eval (fun a => (x a : L)) (tensor j))‖ ≤ (m:ℝ)^power) ∧
        (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power) ∧ (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power) := by
  obtain ⟨a,ha⟩ := nodeFamilyBound (fun i => MvPolynomial.map (algebraMap L ℂ) (tensor i)) gridPower
  obtain ⟨b,hb⟩ := nodeMatrixBound tangent matrix gridPower
  obtain ⟨c,hc⟩ := nodeMatrixBound tangent⁻¹ matrix.adjugate gridPower
  refine ⟨max a (max b c), ?_⟩
  filter_upwards [ha,hb,hc,eventually_ge_atTop 1] with m ht hu hv hm
  intro x hx M
  let z := fun i => (x i : ℂ)
  have hz : ‖z‖ ≤ (m:ℝ)^gridPower := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change ‖(x i : ℂ)‖ ≤ _
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hx i
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨fun _ => (matrix.adjugate.map (eval₂Hom (algebraMap L ℂ) z) * tangent⁻¹)ᵀ,
    ?_, ?_, ?_, ?_⟩
  · intro t
    unfold M
    rw [← Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      (matrix.map _) (matrix.adjugate.map _) _, nodeAdjugate matrix z (hdet z),
      Matrix.one_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD), Matrix.transpose_one]
  · intro j
    rw [integral_eval]
    have h := ht z hz j
    rw [nodeEvalMap] at h
    exact h.trans (pow_le_pow_right₀ hm₁ (le_max_left _ _))
  · intro t i j
    exact ((hu z hz).1 j i).trans (pow_le_pow_right₀ hm₁
      ((le_max_left b c).trans (le_max_right _ _)))
  · intro t i j
    exact ((hv z hz).2 j i).trans (pow_le_pow_right₀ hm₁
      ((le_max_right b c).trans (le_max_right _ _)))

end Q484.Mixed

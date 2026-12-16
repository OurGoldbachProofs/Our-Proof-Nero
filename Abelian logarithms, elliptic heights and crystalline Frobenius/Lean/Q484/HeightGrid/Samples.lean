import Q484.Height.Sampling

namespace Q484.Height

noncomputable section

variable {I J H : Type*}

abbrev PeriodLabels (I J H : Type*) := SampleSpace ℂ I J (H → ℂ × ℂ)

variable (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (τ : ℂ) (hτ : τ ≠ 0)

/-- Tangent coordinates of the exponential parametrization of the torsion labels.
For the two pure columns take H = Fin 2. -/
def labelPeriodFrame : PeriodLabels I J H ≃ₗ[ℂ] PeriodLabels I J H where
  toFun u := (u.1, fun i => Ω (u.2.1 i), fun j => τ * u.2.2.1 j,
    fun k => Ω (u.2.2.2 k))
  invFun u := (u.1, fun i => Ω.symm (u.2.1 i), fun j => τ⁻¹ * u.2.2.1 j,
    fun k => Ω.symm (u.2.2.2 k))
  left_inv := by
    intro u
    simp [hτ]
  right_inv := by
    intro u
    simp [hτ]
  map_add' := by
    intro u v
    simp [mul_add, funext_iff]
  map_smul' := by
    intro c u
    simp [funext_iff, mul_left_comm, smul_eq_mul]

variable (row : J → I) (n : ℂ) (l : I → ℂ × ℂ) (q χ g : J → ℂ)

/-- Recover the jet coordinates from a label increment, first applying the
periods and then solving the triangular equations of (hp-finaljet). -/
def complexSampleMatrix : PeriodLabels I J H ≃ₗ[ℂ] PeriodLabels I J H :=
  (labelPeriodFrame Ω τ hτ).trans (sampleShear row n l q χ g).symm

theorem complexSample_inverse (ξ : PeriodLabels I J H) :
    (complexSampleMatrix Ω τ hτ row n l q χ g).symm ξ =
      (ξ.1, fun i => Ω.symm (ξ.2.1 i - (n * ξ.1) • l i),
       fun j => τ⁻¹ * (ξ.2.2.1 j - χ j * (ξ.2.1 (row j)).1 +
         q j * (ξ.2.1 (row j)).2 - n * ξ.1 * g j),
       fun k => Ω.symm (ξ.2.2.2 k)) := rfl

/-- The comparison block D in (hp-K), with U = τ Ω⁻¹. -/
def complexSampleComparison : PeriodLabels I J H →ₗ[ℂ] PeriodLabels I J H :=
  τ • (labelPeriodFrame Ω τ hτ).symm.toLinearMap

theorem complexSampleComparison_apply (u : PeriodLabels I J H) :
    complexSampleComparison Ω τ hτ u =
      (τ * u.1, fun i => τ • Ω.symm (u.2.1 i), u.2.2.1,
        fun k => τ • Ω.symm (u.2.2.2 k)) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  funext j
  change τ * (τ⁻¹ * u.2.2.1 j) = u.2.2.1 j
  rw [← mul_assoc, mul_inv_cancel₀ hτ, one_mul]

theorem complexSample_increment (ξ : PeriodLabels I J H) :
    τ • (complexSampleMatrix Ω τ hτ row n l q χ g).symm ξ =
      complexSampleComparison Ω τ hτ (sampleShear row n l q χ g ξ) := rfl

variable {A : Type*} [AddCommGroup A] (expE : (ℂ × ℂ) →+ A)

/-- Complex sample arguments with independent torsion and toric labels. -/
def complexSampleArguments (θ : PeriodLabels I J H) : ℂ × (I → A) × (J → ℂ) × (H → A) :=
  (θ.1, fun i => expE (Ω (θ.2.1 i)), fun j => Complex.exp (τ * θ.2.2.1 j),
   fun k => expE (Ω (θ.2.2.2 k)))

theorem complexSample_translate (θ ξ : PeriodLabels I J H) :
    complexSampleArguments Ω τ expE
      (θ + (complexSampleMatrix Ω τ hτ row n l q χ g).symm ξ) =
    (θ.1 + ξ.1,
     fun i => expE (Ω (θ.2.1 i)) + expE (ξ.2.1 i - (n * ξ.1) • l i),
     fun j => Complex.exp (τ * θ.2.2.1 j) *
       Complex.exp (ξ.2.2.1 j - χ j * (ξ.2.1 (row j)).1 +
         q j * (ξ.2.1 (row j)).2 - n * ξ.1 * g j),
     fun k => expE (Ω (θ.2.2.2 k)) + expE (ξ.2.2.2 k)) := by
  rw [complexSample_inverse]
  simp [complexSampleArguments, mul_add, hτ, Complex.exp_add]

end

end Q484.Height


import Q484.Curve.TangentForms

namespace Q484.Curve
open Module
noncomputable section
variable {F K V : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module F V] {n : ℕ}

/-- Linear combinations of the coordinate differentials of a row. -/
def invariantRow (R : V →ₗ[F] (Fin n → F)) :
    (Fin n → F) →ₗ[F] Module.Dual F V where
  toFun x := ∑ i, x i • ((LinearMap.proj i).comp R)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

theorem invariantRow_apply (R : V →ₗ[F] (Fin n → F)) (x : Fin n → F) (v : V) :
    invariantRow R x v = ∑ i, x i * R v i := by
  simp [invariantRow, LinearMap.sum_apply]

theorem invariantRow_injective (R : V →ₗ[F] (Fin n → F)) (hR : Function.Surjective R) :
    Function.Injective (invariantRow R) := by
  intro x y h
  funext i
  obtain ⟨v,hv⟩ := hR (Pi.single i 1)
  have he := DFunLike.congr_fun h v
  simpa [invariantRow_apply,hv,Pi.single_apply] using he

theorem invariantRow_single (R : V →ₗ[F] (Fin n → F)) (p : Fin n) :
    invariantRow R (Pi.single p 1) = (LinearMap.proj p).comp R := by
  ext v
  simp [invariantRow_apply, Pi.single_apply]

variable [IsAlgClosed F] [CharZero K]

def invariantCoefficients (D : Derivation F K K)
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (R : V →ₗ[F] (Fin n → F)) : (Fin n → F) →ₗ[F] K :=
  (formValue D).comp (pull.comp (invariantRow R))

theorem invariantCoefficients_injective (hk : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (hpull : Function.Injective pull)
    (R : V →ₗ[F] (Fin n → F)) (hR : Function.Surjective R) :
    Function.Injective (invariantCoefficients D pull R) :=
  row_form_injective hk D t ht pull hpull (invariantRow R) (invariantRow_injective R hR)

omit [IsAlgClosed F] [CharZero K] in
theorem invariantCoefficients_single (D : Derivation F K K)
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (R : V →ₗ[F] (Fin n → F)) (p : Fin n) :
    invariantCoefficients D pull R (Pi.single p 1) = pull ((LinearMap.proj p).comp R) D := by
  change pull (invariantRow R (Pi.single p 1)) D = _
  rw [invariantRow_single]

end
end Q484.Curve


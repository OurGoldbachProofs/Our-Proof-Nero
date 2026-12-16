import Q484.CompareFull.ModelTensorBound
import Q484.CompareFull.ModelTensorDen
import Q484.CompareFull.MovingHeight

namespace Q484.CompareFull
open Filter MvPolynomial
open scoped Classical
set_option maxHeartbeats 2000000

theorem tensorInputs {L Vars : Type} [Field L] [NumberField L] [Fintype Vars]
    {k d : ℕ} (origin : (Fin k → Fin d) → L)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L) :
    ∃ c₀ : ℕ, 0 < c₀ ∧ ∀ B : ℕ, ∃ A : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ (K : Type) [Field K] [Algebra L K],
    let h₀ := fun j => algebraMap L K (origin j)
    let h₁ := fun (grid : Vars → ℤ) j => eval (fun x => (grid x : K))
      (MvPolynomial.map (algebraMap L K) (tensor j))
    1 ≤ (m:ℝ)^A ∧
    (∀ j, (c₀:K)*h₀ j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ j, ‖ψ (h₀ j)‖ ≤ (m:ℝ)^A) ∧
    (∀ grid j, (c₀:K)*h₁ grid j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ grid : Vars → ℤ, (∀ x, (grid x).natAbs ≤ m^B) →
      ∀ (ψ : K →+* ℂ) j, ‖ψ (h₁ grid j)‖ ≤ (m:ℝ)^A) := by
  obtain ⟨c,hc,b,hb,hd,ha⟩ := movingHeightConstants origin
  obtain ⟨t,ht,hd'⟩ := modelTensorDen tensor
  refine ⟨c*t, Nat.mul_pos hc ht, ?_⟩
  intro B
  obtain ⟨a,ha'⟩ := modelTensorBound tensor B
  refine ⟨a+1, ?_⟩
  filter_upwards [ha', eventually_ge_atTop ⌈b⌉₊] with m hm hm'
  intro K _ _ h₀ h₁
  obtain ⟨hd₀,ha₀⟩ := movingHeightMap (algebraMap L K) origin hd ha
  have hbm : b ≤ (m:ℝ) := (Nat.le_ceil b).trans (Nat.cast_le.mpr hm')
  have h1 := hb.trans hbm
  refine ⟨one_le_pow₀ h1, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [Nat.cast_mul, mul_comm (c:K), mul_assoc]
    exact (integralClosure ℤ K).toSubring.mul_mem ((integralClosure ℤ K).natCast_mem t) (hd₀ j)
  · intro ψ j
    exact (ha₀ ψ j).trans (hbm.trans (le_self_pow₀ h1 (by omega)))
  · intro grid j
    rw [Nat.cast_mul, mul_assoc]
    exact (integralClosure ℤ K).toSubring.mul_mem ((integralClosure ℤ K).natCast_mem c)
      (hd' K grid j)
  · intro grid hg ψ j
    exact (hm grid hg ψ j).trans (pow_le_pow_right₀ h1 (by omega))

#print axioms tensorInputs
end Q484.CompareFull

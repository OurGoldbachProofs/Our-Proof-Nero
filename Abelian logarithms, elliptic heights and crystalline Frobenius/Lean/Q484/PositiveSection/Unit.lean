import Q484.PositiveSection.Transport
namespace Q484.PositiveSection
variable {I X : Type*} [Fintype I] [TopologicalSpace X]
noncomputable def unitFactor (z : X → I → ℂ) (x : X) : ℂ :=
  ((Real.sqrt (1 + ∑ i, ‖z x i‖^2))⁻¹ : ℝ)

theorem unitFactor_continuous (z : X → I → ℂ) (hz : ∀ i, Continuous (fun x => z x i)) :
    Continuous (unitFactor z) := by
  unfold unitFactor
  have h : Continuous (fun x => Real.sqrt (1 + ∑ i, ‖z x i‖^2)) :=
    (continuous_const.add (continuous_finsetSum _ (fun i _ => (hz i).norm.pow 2))).sqrt
  exact Complex.continuous_ofReal.comp (h.inv₀ (fun x => by positivity))

theorem unitFactor_normalized (z : X → I → ℂ) (x : X) :
    ‖unitFactor z x‖^2 + ∑ i, ‖z x i * unitFactor z x‖^2 = 1 := by
  simp only [norm_mul, mul_pow, ← Finset.sum_mul]
  have he (a b : ℝ) : a + b * a = (1 + b) * a := by ring
  rw [he, unitFactor, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity),
    mul_inv_cancel₀ (by positivity)]

theorem unitFactor_section (z : X → I → ℂ) (x : X) (i : I) :
    ‖unitFactor z x * z x i‖ ≤ 1 := by
  classical
  rw [mul_comm]
  have hb : ‖z x i * unitFactor z x‖^2 ≤ ∑ j, ‖z x j * unitFactor z x‖^2 :=
    Finset.single_le_sum (f := fun j => ‖z x j * unitFactor z x‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [unitFactor_normalized z x, sq_nonneg ‖unitFactor z x‖]
theorem unitFactor_transition {F B J : Type*} [Field F] [Algebra F ℂ] [CommRing B]
    [Algebra F B] [Fintype J] (z : X → I → ℂ) (x : X) (b : J → B)
    (φ : B →ₐ[F] ℂ) (p : Option J ≃ Option I) (h : ℂ)
    (hr : ∀ j, (Option.elim (p j) 1 (z x)) * unitFactor z x =
      Option.elim j 1 (fun k => φ (b k)) * h) :
    ‖h‖ = ‖frame b φ‖ := by
  apply frame_of_coordinates b φ h (fun k => φ (b k) * h) (fun _ => rfl)
  have he := Equiv.sum_comp p (fun j => ‖Option.elim j 1 (z x) * unitFactor z x‖ ^ 2)
  simp only [hr] at he
  simp only [Fintype.sum_option, Option.elim, one_mul] at he
  exact he.trans (unitFactor_normalized z x)
end Q484.PositiveSection



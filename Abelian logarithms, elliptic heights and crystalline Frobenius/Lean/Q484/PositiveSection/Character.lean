import Mathlib
namespace Q484.PositiveSection
noncomputable section
variable {I V G : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)

def phase (m : I → ℤ) (z : I → ℂ) : ℂ :=
  2 * Real.pi * Complex.I * ∑ i, (m i : ℂ) * z i

include ker in
theorem phase_eq (m : I → ℤ) {z w : I → ℂ} (h : exp (e z) = exp (e w)) :
    Complex.exp (phase m z) = Complex.exp (phase m w) := by
  have hz := (ker (z - w)).mp (by rw [map_sub, map_sub, h, sub_self])
  choose a ha using hz
  have he : phase m z - phase m w = (↑(∑ i, m i * a i) : ℂ) * (2 * Real.pi * Complex.I) := by
    unfold phase
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_comm]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub, ← Pi.sub_apply, ha]
  apply (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp
  rw [← Complex.exp_sub, he]
  simpa only [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (∑ i, m i * a i)

def character (m : I → ℤ) (x : G) : ℂ := by
  classical
  exact if h : ∃ z, exp (e z) = x then Complex.exp (phase m h.choose) else 0

include ker in
theorem character_exp (m : I → ℤ) (z : I → ℂ) :
    character e exp m (exp (e z)) = Complex.exp (phase m z) := by
  classical
  have h : ∃ w, exp (e w) = exp (e z) := ⟨z, rfl⟩
  rw [character, dite_eq_left h]
  exact phase_eq e exp ker m h.choose_spec

include ker in
theorem character_analytic {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (m : I → ℤ) (s : W → G) (x : W) (l : W → I → ℂ)
    (hl : ∀ i, AnalyticAt ℂ (fun y => l y i) x)
    (he : ∀ᶠ y in nhds x, exp (e (l y)) = s y) :
    AnalyticAt ℂ (fun y => character e exp m (s y)) x := by
  have ha : AnalyticAt ℂ (fun y => Complex.exp (phase m (l y))) x := by
    unfold phase
    exact (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (hl i))).cexp
  apply ha.congr
  filter_upwards [he] with y hy
  simp only [← hy, character_exp e exp ker]

end
end Q484.PositiveSection



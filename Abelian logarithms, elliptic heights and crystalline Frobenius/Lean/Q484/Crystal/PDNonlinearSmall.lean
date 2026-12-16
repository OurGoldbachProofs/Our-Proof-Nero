import Q484.Crystal.PDNonlinear
import Q484.Crystal.PDSectionSmall

namespace Q484.Crystal
open KaehlerDifferential Polynomial
universe u
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  {I : Ideal A} {J : Ideal B}

theorem lineIntegral_nonlinear (h : DividedPowers I) (k : DividedPowers J)
    (hf : h.IsDPMorphism k (algebraMap A B)) (x δ : A) (hd : δ ∈ I)
    (y z : B) (hy : z-y ∈ J) (Q : R[X])
    (hx : algebraMap A B x = aeval y Q) (hz : algebraMap A B (x+δ) = aeval z Q)
    (w : Ω[R[X]⁄R]) :
    algebraMap A B (lineIntegral h x δ w) =
      lineIntegral k y (z-y) ((polynomialEquiv R w).comp Q • D R R[X] Q) := by
  have e := pdIntegral_nonlinear h k (algebraMap A B) hf hd x y z hy
    ((polynomialEquiv R w).map (algebraMap R A)) (Q.map (algebraMap R B))
    (by rw [eval_map, ← aeval_def, hx]) (by rw [eval_map, ← aeval_def, hz])
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R A B] at e
  change _ = pdEvaluate k (z-y) (pdIntegral y
    ((polynomialEquiv R ((polynomialEquiv R w).comp Q • D R R[X] Q)).map (algebraMap R B)))
  rw [map_smul, polynomialEquiv_D, smul_eq_mul, Polynomial.map_mul,
    Polynomial.map_comp, ← derivative_map]
  exact e

theorem lineIntegral_nonlinear_small (h : DividedPowers I) (k : DividedPowers J)
    (hf : h.IsDPMorphism k (algebraMap A B)) (x δ : A) (hd : δ ∈ I)
    (y z : B) (hy : z-y ∈ J) (Q : R[X])
    (hx : algebraMap A B x = aeval y Q) (hz : algebraMap A B (x+δ) = aeval z Q)
    (high : ∀ n : ℕ, 2 ≤ n → k.dpow n (z-y) = 0)
    (G : Ω[R[X]⁄R] →ₗ[R] B)
    (dG : ∀ P, G (D R R[X] P) = aeval z P - aeval y P)
    (sG : ∀ (P : R[X]) w, G (P • w) = aeval y P * G w)
    (w : Ω[R[X]⁄R]) :
    algebraMap A B (lineIntegral h x δ w) =
      G ((polynomialEquiv R w).comp Q • D R R[X] Q) := by
  rw [lineIntegral_nonlinear h k hf x δ hd y z hy Q hx hz,
    lineIntegral_small k y z hy high G dG sG]

theorem pd_high_of_square_zero (k : DividedPowers J) (b : B) (hb : b ∈ J)
    (sq : b^2 = 0) (two : IsUnit (2 : B) ∨ k.dpow 2 b = 0)
    (higher : ∀ n : ℕ, 3 ≤ n → k.dpow n b = 0) :
    ∀ n : ℕ, 2 ≤ n → k.dpow n b = 0 := by
  intro n hn
  by_cases e : n = 2
  · subst n
    rcases two with hu | h₂
    · have h := pd_power k hb 2
      rw [sq] at h
      norm_num [Nat.factorial] at h
      exact hu.mul_left_cancel (h.symm.trans (mul_zero _).symm)
    · exact h₂
  exact higher n (by omega)

end Q484.Crystal

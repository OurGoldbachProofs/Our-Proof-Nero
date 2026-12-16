import Q484.Crystal.PDSection
import Q484.Crystal.KahlerSmall

namespace Q484.Crystal
open KaehlerDifferential Polynomial
universe u
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  {I : Ideal A} {J : Ideal B}

theorem pd_system_natural (h : DividedPowers I) (k : DividedPowers J)
    (hf : h.IsDPMorphism k (algebraMap A B)) {M N : Type*} (l : M → N)
    (x : M → A) (y : N → B) (hx : ∀ i j, x j - x i ∈ I)
    (hy : ∀ i j, y j - y i ∈ J) (xy : ∀ i, algebraMap A B (x i) = y (l i))
    (cx : ∀ i j (n : ℕ), D R A (h.dpow (n+1) (x j - x i)) =
      h.dpow n (x j - x i) • D R A (x j - x i))
    (cy : ∀ i j (n : ℕ), D R B (k.dpow (n+1) (y j - y i)) =
      k.dpow n (y j - y i) • D R B (y j - y i)) :
    let P := linePrimitiveSystem h x hx cx
    let Q := linePrimitiveSystem k y hy cy
    (∀ i t, algebraMap A B (P.f i t) = Q.f (l i) t) ∧
    (∀ i w, KaehlerDifferential.map R R A B (P.pull i w) = Q.pull (l i) w) ∧
    (∀ i j w, algebraMap A B (P.integral i j w) = Q.integral (l i) (l j) w) :=
  pd_section_natural (R := R) h k hf l x y hx xy

theorem pd_first_order (h : DividedPowers I) (δ : A) (hd : δ ∈ I)
    (high : ∀ n : ℕ, 2 ≤ n → h.dpow n δ = 0) (g : ℕ →₀ A) :
    pdEvaluate h δ (pdPrimitive g) = g 0 * δ := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg,add_mul]
  | single n a =>
    rw [pdPrimitive_single]
    cases n with
    | zero => simp [pdEvaluate, h.dpow_one hd]
    | succ n => simp [pdEvaluate, high _ (show 2 ≤ n+1+1 by omega)]

theorem lineIntegral_small (h : DividedPowers I) (x y : A) (hd : y-x ∈ I)
    (high : ∀ n : ℕ, 2 ≤ n → h.dpow n (y-x) = 0)
    (G : Ω[R[X]⁄R] →ₗ[R] A)
    (dG : ∀ P, G (D R R[X] P) = aeval y P - aeval x P)
    (sG : ∀ (P : R[X]) w, G (P • w) = aeval x P * G w)
    (w : Ω[R[X]⁄R]) : lineIntegral h x (y-x) w = G w := by
  change pdEvaluate h (y-x) (pdPrimitive (lineExpansion x (polynomialEquiv R w))) = _
  rw [pd_first_order h _ hd high, lineExpansion_zero]
  have e : (polynomialEquiv R w) • D R R[X] X = w := by
    apply (polynomialEquiv R).injective
    rw [map_smul, polynomialEquiv_D, derivative_X, smul_eq_mul, mul_one]
  exact (show _ = G ((polynomialEquiv R w) • D R R[X] X) by
    rw [sG, dG, aeval_X, aeval_X]).trans (congrArg G e)

theorem lineIntegral_small_exists (h : DividedPowers I) (x y : A) (hd : y-x ∈ I)
    (high : ∀ n : ℕ, 2 ≤ n → h.dpow n (y-x) = 0) :
    (∀ P : R[X], lineIntegral h x (y-x) (D R R[X] P) = aeval y P - aeval x P) ∧
    ∀ (P : R[X]) (w : Ω[R[X]⁄R]), lineIntegral h x (y-x) (P • w) =
      aeval x P * lineIntegral h x (y-x) w := by
  have sq : (y-x)^2 = 0 := by rw [pd_power h hd, high 2 le_rfl, mul_zero]
  have div (P : R[X]) : y-x ∣ aeval y P - aeval x P := by
    have e := pd_exact h hd x (P.map (algebraMap R A))
    rw [show x + (y-x) = y by abel, eval_map, eval_map, ← aeval_def, ← aeval_def,
      pdIntegral, pd_first_order h _ hd high] at e
    rw [← e]
    exact dvd_mul_left _ _
  obtain ⟨G,dG,sG⟩ := smallIntegral (aeval x : R[X] →ₐ[R] A) (aeval y) (by
    intro P Q
    obtain ⟨a,ha⟩ := div P
    obtain ⟨b,hb⟩ := div Q
    rw [ha,hb,mul_mul_mul_comm,← pow_two,sq,zero_mul])
  have eq : (lineIntegral h x (y-x) : Ω[R[X]⁄R] →ₗ[R] A) = G :=
    LinearMap.ext (lineIntegral_small h x y hd high G dG sG)
  rw [eq]
  exact ⟨dG,sG⟩

end Q484.Crystal

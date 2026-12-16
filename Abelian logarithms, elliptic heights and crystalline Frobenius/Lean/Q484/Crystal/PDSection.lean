import Q484.Crystal.KahlerLinePD
import Q484.Crystal.PDChange

namespace Q484.Crystal
open KaehlerDifferential Polynomial
universe u
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  {I : Ideal A} {J : Ideal B}

theorem pd_section_map (x : A) (P : R[X]) :
    algebraMap A B (aeval x P) = aeval (algebraMap A B x) P := by
  have he : (IsScalarTower.toAlgHom R A B).comp (aeval x) =
      (aeval (algebraMap A B x) : R[X] →ₐ[R] B) := by
    ext
    simp
  exact DFunLike.congr_fun he P

theorem linePull_map (x : A) (w : Ω[R[X]⁄R]) :
    KaehlerDifferential.map R R A B (linePull x w) = linePull (algebraMap A B x) w := by
  change KaehlerDifferential.map R R A B
    (aeval x (polynomialEquiv R w) • D R A x) =
      aeval (algebraMap A B x) (polynomialEquiv R w) • D R B (algebraMap A B x)
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul B, pd_section_map]

theorem lineIntegral_map (h : DividedPowers I) (k : DividedPowers J)
    (hf : h.IsDPMorphism k (algebraMap A B)) (x δ : A) (hd : δ ∈ I)
    (w : Ω[R[X]⁄R]) :
    algebraMap A B (lineIntegral h x δ w) =
      lineIntegral k (algebraMap A B x) (algebraMap A B δ) w := by
  have e := pdIntegral_baseChange h k (algebraMap A B) hf hd x
    ((polynomialEquiv R w).map (algebraMap R A))
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R A B] at e
  exact e

theorem pd_section_natural (h : DividedPowers I) (k : DividedPowers J)
    (hf : h.IsDPMorphism k (algebraMap A B)) {M N : Type*} (l : M → N)
    (x : M → A) (y : N → B) (hx : ∀ i j, x j - x i ∈ I)
    (hy : ∀ i, algebraMap A B (x i) = y (l i)) :
    (∀ i (P : R[X]), algebraMap A B (aeval (x i) P) = aeval (y (l i)) P) ∧
    (∀ i (w : Ω[R[X]⁄R]), KaehlerDifferential.map R R A B (linePull (x i) w) =
      linePull (y (l i)) w) ∧
    (∀ i j (w : Ω[R[X]⁄R]), algebraMap A B (lineIntegral h (x i) (x j - x i) w) =
      lineIntegral k (y (l i)) (y (l j) - y (l i)) w) := by
  refine ⟨fun i P => ?_, fun i w => ?_, fun i j w => ?_⟩
  · rw [pd_section_map, hy]
  · rw [linePull_map, hy]
  · rw [lineIntegral_map h k hf _ _ (hx i j), map_sub, hy, hy]

end Q484.Crystal

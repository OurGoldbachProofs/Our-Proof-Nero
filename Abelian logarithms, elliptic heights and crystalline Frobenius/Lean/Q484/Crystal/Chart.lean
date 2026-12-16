import Q484.Crystal.KatzOrbit
import Q484.Crystal.SurfacePrime

namespace Q484.Crystal

open Polynomial
noncomputable section

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Coordinates z = M₀₀ and x = M₀₁ of the dense chart. -/
def chartEval (F : Type*) [Field F] [Algebra F K] (z x : K) :
    Polynomial (Polynomial F) →+* K :=
  eval₂RingHom (eval₂RingHom (algebraMap F K) z) x

private def chartVars (F : Type*) [Field F] :
    Polynomial (Polynomial F) →+* MvPolynomial (Fin 2 × Fin 2) F :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X (0,0))) (MvPolynomial.X (0,1))

private theorem chart_comp (M : Matrix (Fin 2) (Fin 2) K) (p : Polynomial (Polynomial F)) :
    MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 => M ij.1 ij.2) (chartVars F p) =
      chartEval F (M 0 0) (M 0 1) p := by
  suffices he : (MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 => M ij.1 ij.2)).toRingHom.comp
      (chartVars F) = chartEval F (M 0 0) (M 0 1) from DFunLike.congr_fun he p
  ext <;> simp [chartVars, chartEval]

private theorem chart_base (z x : F) (p : Polynomial (Polynomial F)) :
    chartEval F (algebraMap F K z) (algebraMap F K x) p =
      algebraMap F K (eval z (eval (C x) p)) := by
  suffices he : chartEval F (algebraMap F K z) (algebraMap F K x) =
      (algebraMap F K).comp ((evalRingHom z).comp (evalRingHom (C x)))
      from DFunLike.congr_fun he p
  ext <;> simp [chartEval]

theorem chart_injective [Infinite F] {M : Matrix (Fin 2) (Fin 2) K}
    (gen : KatzOrbit F M) : Function.Injective (chartEval F (M 0 0) (M 0 1)) := by
  classical
  suffices h : ∀ p : Polynomial (Polynomial F), chartEval F (M 0 0) (M 0 1) p = 0 → p = 0 by
    intro p q hpq
    exact sub_eq_zero.mp (h (p-q) (by rw [map_sub, hpq, sub_self]))
  intro p hp
  have horbit := gen (chartVars F p) ((chart_comp M p).trans hp)
  have hs : ∀ x : F, eval (C x) (p * X) = 0 := by
    intro x
    rw [eval_mul, eval_X]
    by_cases hx : x = 0
    · simp [hx]
    suffices h : eval (C x) p = 0 by rw [h, zero_mul]
    apply Polynomial.funext
    intro z
    rw [eval_zero]
    apply (algebraMap F K).injective
    rw [map_zero, ← chart_base]
    let a := algebraMap F K z
    let b := algebraMap F K x
    have hb : b ≠ 0 := by simpa [b] using hx
    let T : Matrix (Fin 2) (Fin 2) K :=
      !![a, b; (a * (M.trace - a) - M.det) / b, M.trace - a]
    have ht : M.trace = T.trace := by simp [T, Matrix.trace, Fin.sum_univ_two]
    have hd : M.det = T.det := by
      simp [T, Matrix.det_fin_two, mul_div_cancel₀ _ hb]
    exact (chart_comp T p).symm.trans (horbit T ht hd)
  have hz : p * X = 0 := by
    by_contra hne
    have hfin := (p * X).roots.toFinset.finite_toSet
    have hsub : Set.range (C : F →+* Polynomial F) ⊆
        (↑(p * X).roots.toFinset : Set (Polynomial F)) := by
      rintro _ ⟨x, rfl⟩
      simpa [Polynomial.mem_roots hne, Polynomial.IsRoot] using hs x
    exact (Set.infinite_range_of_injective Polynomial.C_injective) (hfin.subset hsub)
  exact (mul_eq_zero.mp hz).resolve_right X_ne_zero

/-- The full ideal in the three coordinates remaining after eliminating M₁₁. -/
theorem chart_relation_ideal [Infinite F] {M : Matrix (Fin 2) (Fin 2) K}
    (gen : KatzOrbit F M) (t d : F) (ht : algebraMap F K t = M.trace)
    (hd : algebraMap F K d = M.det) :
    RingHom.ker (eval₂RingHom (chartEval F (M 0 0) (M 0 1)) (M 1 0)) =
      Ideal.span {C X * X - C (C (X * (C t - X) - C d))} := by
  apply surface_trace_det_kernel _ (chart_injective gen)
  simp [chartEval, ht, hd, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]

end
end Q484.Crystal

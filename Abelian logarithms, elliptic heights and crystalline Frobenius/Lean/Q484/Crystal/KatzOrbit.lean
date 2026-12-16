import Mathlib

namespace Q484.Crystal
open MvPolynomial
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private abbrev Mat2 (R : Type*) := Matrix (Fin 2) (Fin 2) R
private abbrev entry (M : Mat2 K) := fun ij : Fin 2 × Fin 2 => M ij.1 ij.2

def KatzOrbit (F : Type*) [Field F] [Algebra F K] (M : Mat2 K) : Prop :=
  ∀ p : MvPolynomial (Fin 2 × Fin 2) F, aeval (entry M) p = 0 →
    ∀ T : Mat2 K, M.trace = T.trace → M.det = T.det → aeval (entry T) p = 0

theorem katz_lower {M : Mat2 K} (gen : KatzOrbit F M) : M 1 0 ≠ 0 := by
  intro h
  have hh := gen (X (1,0)) (by simpa [entry] using h)
    !![M.trace, -M.det; 1, 0] (by simp [Matrix.trace, Fin.sum_univ_two])
    (by simp [Matrix.det_fin_two])
  simp [entry] at hh

private lemma clearKatz (a : Fin 2 → F) (p : MvPolynomial (Fin 2) F) :
    ∃ (q : MvPolynomial (Fin 2 × Fin 2) F) (n : ℕ), ∀ M : Mat2 K, M 1 0 ≠ 0 →
      aeval (entry M) q = M 1 0 ^ n *
        aeval (fun i => (algebraMap F K (a i) - M 1 1) / M 1 0) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by intros; simp⟩
  | add p r hp hr =>
    obtain ⟨q,n,hq⟩ := hp
    obtain ⟨s,m,hs⟩ := hr
    refine ⟨q * X (1,0)^m + s * X (1,0)^n, n+m, ?_⟩
    intro M h
    rw [map_add,map_mul,map_mul,hq M h,hs M h,map_pow,map_pow,aeval_X,
      map_add,pow_add]
    simp only [entry]
    ring
  | mul_X p i hp =>
    obtain ⟨q,n,hq⟩ := hp
    refine ⟨q * (C (a i) - X (1,1)), n+1, ?_⟩
    intro M h
    rw [map_mul,hq M h,map_sub,aeval_C,aeval_X,map_mul,aeval_X,pow_succ]
    simp only [entry]
    field_simp

theorem katz_independent [Infinite F] {M : Mat2 K} (gen : KatzOrbit F M)
    (a : Fin 2 → F) (hne : a 0 ≠ a 1)

    :
    AlgebraicIndependent F (fun i => (algebraMap F K (a i) - M 1 1) / M 1 0) := by
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨q,n,hq⟩ := clearKatz (K := K) a p
  have hz := gen q (by rw [hq M (katz_lower gen), hp, mul_zero])
  have hh : p * (X 0 - X 1) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_sub,eval_X,eval_X,map_zero]
    by_cases e : x 0 = x 1
    · rw [e,sub_self,mul_zero]
    apply mul_eq_zero.mpr
    left
    let c := (algebraMap F K (a 0) - algebraMap F K (a 1)) /
      (algebraMap F K (x 0) - algebraMap F K (x 1))
    have inj := (algebraMap F K).injective
    have d := sub_ne_zero.mpr (inj.ne e)
    have hc : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr (inj.ne hne)) d
    let b := algebraMap F K (a 0) - c * algebraMap F K (x 0)
    let T : Mat2 K := !![M.trace-b, ((M.trace-b)*b-M.det)/c; c,b]
    have ht' : M.trace = T.trace := by simp [T, Matrix.trace, Fin.sum_univ_two]
    have hd' : M.det = T.det := by
      simp [T, Matrix.det_fin_two, div_mul_cancel₀ _ hc]
    have h := hz T ht' hd'
    rw [hq T (by simpa [T] using hc)] at h
    have he : (fun i => (algebraMap F K (a i) - T 1 1) / T 1 0) =
        (algebraMap F K) ∘ x := by
      funext i
      change (algebraMap F K (a i) - b) / c = algebraMap F K (x i)
      rw [div_eq_iff hc]
      have hmul : c * (algebraMap F K (x 0) - algebraMap F K (x 1)) =
          algebraMap F K (a 0) - algebraMap F K (a 1) := div_mul_cancel₀ _ d
      unfold b
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · ring
      · linear_combination hmul
    rw [he] at h
    apply inj
    rw [map_zero]
    have comp : (aeval ((algebraMap F K) ∘ x) : MvPolynomial (Fin 2) F →ₐ[F] K) =
        (Algebra.ofId F K).comp (aeval x) := by ext i; simp
    rw [comp] at h
    simpa [T, aeval_eq_eval] using
      (mul_eq_zero.mp h).resolve_left (pow_ne_zero n (by simpa [T] using hc))
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr
    (MvPolynomial.X_injective.ne (by decide : (0 : Fin 2) ≠ 1)))

end Q484.Crystal



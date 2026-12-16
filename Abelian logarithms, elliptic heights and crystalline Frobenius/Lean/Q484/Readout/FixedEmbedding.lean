import Mathlib

namespace Q484.Readout
open MvPolynomial Matrix

variable {F K ι n : Type*} [Field F] [Field K] [Algebra F K]
  {σ : F →+* ℂ} {ρ : K →+* ℂ}

/-- Polynomial values at a prolongation of a fixed embedding. -/
theorem fixedEmbedding_eval (h : ρ.comp (algebraMap F K) = σ)
    (x : ι → K) (p : MvPolynomial ι F) :
    ρ (eval x (p.map (algebraMap F K))) = eval (ρ ∘ x) (p.map σ) := by
  rw [eval_map, eval_map, eval₂_comp_left, h]

theorem fixedEmbedding_integral (h : ρ.comp (algebraMap F K) = σ)
    (u : ι → ℤ) (p : MvPolynomial ι F) :
    ρ (eval (fun i => (u i : K)) (p.map (algebraMap F K))) =
      eval (fun i => (u i : ℂ)) (p.map σ) := by
  rw [fixedEmbedding_eval h]
  simp only [Function.comp_def, map_intCast]

theorem fixedEmbedding_integral_eq {ρ' : K →+* ℂ}
    (h : ρ.comp (algebraMap F K) = σ) (h' : ρ'.comp (algebraMap F K) = σ)
    (u : ι → ℤ) (p : MvPolynomial ι F) :
    ρ (eval (fun i => (u i : K)) (p.map (algebraMap F K))) =
      ρ' (eval (fun i => (u i : K)) (p.map (algebraMap F K))) := by
  rw [fixedEmbedding_integral h, fixedEmbedding_integral h']

theorem fixedEmbedding_matrix (h : ρ.comp (algebraMap F K) = σ)
    (x : ι → K) (A : Matrix n n (MvPolynomial ι F)) :
    (A.map (fun p => eval x (p.map (algebraMap F K)))).map ρ =
      A.map (fun p => eval (ρ ∘ x) (p.map σ)) := by
  apply Matrix.ext
  intro i j
  exact fixedEmbedding_eval h x (A i j)

variable [Fintype n] [DecidableEq n]

theorem fixedEmbedding_det (h : ρ.comp (algebraMap F K) = σ)
    (x : ι → K) (A : Matrix n n (MvPolynomial ι F)) :
    ρ (A.map (fun p => eval x (p.map (algebraMap F K)))).det =
      (A.map (fun p => eval (ρ ∘ x) (p.map σ))).det := by
  rw [← fixedEmbedding_matrix h x A]
  exact ρ.map_det _

theorem fixedEmbedding_adjugate (h : ρ.comp (algebraMap F K) = σ)
    (x : ι → K) (A : Matrix n n (MvPolynomial ι F)) :
    (A.map (fun p => eval x (p.map (algebraMap F K)))).adjugate.map ρ =
      (A.map (fun p => eval (ρ ∘ x) (p.map σ))).adjugate := by
  rw [← fixedEmbedding_matrix h x A]
  exact ρ.map_adjugate _

end Q484.Readout

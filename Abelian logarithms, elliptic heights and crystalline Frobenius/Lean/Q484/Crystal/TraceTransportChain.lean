import Q484.Crystal.Transport

namespace Q484.Crystal

variable {D : Type*} [CommRing D]
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module D (H n)]

def tracePullChain (f : ∀ n, H (n+1) →ₗ[D] H n) : ∀ n, H n →ₗ[D] H 0
  | 0 => LinearMap.id
  | n+1 => (tracePullChain f n).comp (f n)

theorem trace_pull_chain_rows (f : ∀ n, H (n+1) →ₗ[D] H n)
    (e : ∀ n, Fin 2 → H n) (B : ℕ → Matrix (Fin 2) (Fin 2) D)
    (step : ∀ n i, f n (e (n+1) i) = ∑ j, B n i j • e n j) (n : ℕ) (i : Fin 2) :
    tracePullChain f n (e n i) = ∑ j, frobeniusProduct B n i j • e 0 j := by
  classical
  induction n generalizing i with
  | zero =>
    simp [tracePullChain,frobeniusProduct,Matrix.one_apply]
  | succ n ih =>
    rw [tracePullChain,LinearMap.comp_apply,step,map_sum]
    simp only [map_smul,ih,Finset.smul_sum,smul_smul,frobeniusProduct,
      Matrix.mul_apply,Finset.sum_smul]
    rw [Finset.sum_comm]

theorem trace_pull_chain_independent (f : ∀ n, H (n+1) →ₗ[D] H n)
    (e : ∀ n, Fin 2 → H n) (B : ℕ → Matrix (Fin 2) (Fin 2) D)
    (step : ∀ n i, f n (e (n+1) i) = ∑ j, B n i j • e n j)
    (ind : LinearIndependent D (e 0)) (n : ℕ) (g : H n →ₗ[D] H 0)
    (h : g = tracePullChain f n)
    (A : Matrix (Fin 2) (Fin 2) D)
    (ha : ∀ i, g (e n i) = ∑ j, A i j • e 0 j) :
    A = frobeniusProduct B n := by
  subst g
  apply Matrix.ext
  intro i j
  apply sub_eq_zero.mp
  refine Fintype.linearIndependent_iff.mp ind
    (fun k => A i k - frobeniusProduct B n i k) ?_ j
  simp only [sub_smul,Finset.sum_sub_distrib,← ha,trace_pull_chain_rows f e B step,sub_self]

end Q484.Crystal

import Q473Plus.Lie.TraceRank
import Q473Plus.Lie.ConjRank
namespace Q473Plus.Lie.Nearby
open Matrix Primes
variable {N I K B : Type} [Fintype N] [DecidableEq N] [Fintype I] [Field K]

theorem trace_multiplicity {E : Subalgebra K (Matrix N N K)} {e dual : I → Matrix N N K}
    (hb : TraceBases E e dual) (S : Matrix (N × N) (N × N) K)
    (hS : ∀ i j a b, S (i,j) (a,b) = ∑ t, e t i a * dual t j b)
    (hfixed : ∀ w : N × N → K, S.mulVec w = w → w = 0)
    {m d : B → ℕ} (index : (Σ i, Fin (m i) × Fin (d i)) ≃ N)
    (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i)
    (P Q : Matrix N N K) (inv : Q * P = 1)
    (units : ∀ i (a : Fin (d i)), blockUnit index K i a a ∈
      (fun X => P * X * Q) '' (E : Set (Matrix N N K))) :
    ∀ i, 2 ≤ m i := by
  apply multiplicity_ge_two index hm hd _ units
  apply conj_no_rank_one P Q inv
  intro u v h
  apply Matrix.ext
  intro i j
  by_contra hij
  apply no_rankOne_of_trace_tensor hb S hS hfixed _ h
  refine ⟨⟨i,j,hij⟩,?_⟩
  intro k l a b
  simp only [vecMulVec,Matrix.of_apply]
  ring
end Q473Plus.Lie.Nearby

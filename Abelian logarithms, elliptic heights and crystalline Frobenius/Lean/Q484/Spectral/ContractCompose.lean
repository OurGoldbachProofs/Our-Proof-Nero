import Q484.Spectral.DirectSum

namespace Q484.Spectral

open scoped Classical

/-- Compose local restrictions without imposing any nonemptiness conditions. -/
theorem contractSites_comp {S : Type*} [Fintype S]
    {d : S → Type*} {e : S → Type*} {f : S → Type*}
    [∀ i, Fintype (d i)] [∀ i, Fintype (e i)] [∀ i, Fintype (f i)]
    (A : ∀ i, Matrix (d i) (e i) ℂ) (B : ∀ i, Matrix (e i) (f i) ℂ)
    (T : (∀ i, f i) → ℂ) :
    contractSites A (contractSites B T) = contractSites (fun i => A i * B i) T := by
  funext x
  simp only [contractSites, Finset.mul_sum, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_sum (fun i (y : e i) => A i (x i) y * B i y (z i))]
  simp only [Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]

end Q484.Spectral

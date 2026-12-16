import Q473Plus.Lie.Primes

/-! The trace tensor fixes a nonzero decomposable vector whenever
the algebra contains a rank-one matrix. Both trace expansions are
written entrywise, so no choice of a tensor-product basis is needed. -/
namespace Q473Plus.Lie.Primes
open Q473.Rank

variable {N I K : Type} [Fintype N] [Fintype I] [Field K]

theorem rankOne_sandwich (x a : Matrix N N K) (hx : minorsVanish x) (i j : N) :
    (x * a * x) i j = (x * a).trace * x i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  calc
    x i l * a l k * x k j = x i l * x k j * a l k := by ring
    _ = x k l * a l k * x i j := by rw [hx i k l j]; ring

/-- Reconstruction formulas for the trace-dual bases of a matrix algebra. -/
structure TraceBases [DecidableEq N] (E : Subalgebra K (Matrix N N K))
    (e dual : I → Matrix N N K) : Prop where
  basis_mem : ∀ t, e t ∈ E
  dual_mem : ∀ t, dual t ∈ E
  expand : ∀ a ∈ E, ∀ i j, ∑ t, (a * dual t).trace * e t i j = a i j
  expand_dual : ∀ a ∈ E, ∀ i j, ∑ t, (a * e t).trace * dual t i j = a i j

theorem trace_tensor_column [DecidableEq N]
    {E : Subalgebra K (Matrix N N K)} {e dual : I → Matrix N N K}
    (hb : TraceBases E e dual) (x : Matrix N N K) (hx : x ∈ E)
    (hr : minorsVanish x) (i j c : N) :
    ∑ t, (e t * x) i c * (dual t * x) j c = x i c * x j c := by
  have hexp (s : I) :
      ∑ t, (x * e s * dual t).trace * (e t * x) i c = (x * e s * x) i c := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [← mul_assoc, ← Finset.sum_mul]
    have h := hb.expand _ (E.mul_mem hx (hb.basis_mem s)) i k
    rw [h, Matrix.mul_apply]
  calc
    _ = ∑ t, ∑ s, (x * e s * dual t).trace * (e t * x) i c * dual s j c := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← hb.expand_dual _ (E.mul_mem (hb.dual_mem t) hx) j c, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Matrix.mul_assoc (dual t) x (e s), Matrix.trace_mul_comm (dual t) (x * e s)]
      ring
    _ = ∑ s, (x * e s * x) i c * dual s j c := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_mul, hexp s]
    _ = x i c * x j c := by
      conv_rhs => rw [← hb.expand_dual x hx j c, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [rankOne_sandwich x _ hr]
      ring

theorem no_rankOne_of_trace_tensor [DecidableEq N]
    {E : Subalgebra K (Matrix N N K)} {e dual : I → Matrix N N K}
    (hb : TraceBases E e dual) (S : Matrix (N × N) (N × N) K)
    (hS : ∀ i j a b, S (i,j) (a,b) = ∑ t, e t i a * dual t j b)
    (hfixed : ∀ w : N × N → K, S.mulVec w = w → w = 0)
    (x : Matrix N N K) (hx : x ∈ E) : ¬ hasRankOne x := by
  rintro ⟨⟨r, c, hrc⟩, hr⟩
  let w : N × N → K := fun ij => x ij.1 c * x ij.2 c
  have hw : S.mulVec w = w := by
    funext ij
    obtain ⟨i,j⟩ := ij
    change (∑ ab : N × N, S (i,j) ab * (x ab.1 c * x ab.2 c)) = x i c * x j c
    rw [← trace_tensor_column hb x hx hr i j c]
    simp only [Fintype.sum_prod_type, hS, Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro a _
    ring
  exact mul_ne_zero hrc hrc (congrFun (hfixed w hw) (r,r))

end Q473Plus.Lie.Primes

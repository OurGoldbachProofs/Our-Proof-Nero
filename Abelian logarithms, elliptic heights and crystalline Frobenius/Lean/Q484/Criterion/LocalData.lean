import Q484.Criterion.LocalCongruence

namespace Q484.Criterion

open NumberField Q484.Spectral

structure LocalData {K : Type*} [Field K] (fp : K) (F J : Type)
    [Field F] [NumberField F] (q : ℕ) (R : Ideal (RingOfIntegers F) → Subring F) where
  L : Type
  s : Finset (Ideal (RingOfIntegers F))
  samples : Ideal (RingOfIntegers F) → Finset L
  ξ : F
  A : J → F
  lift : Ideal (RingOfIntegers F) → L → F
  T : Ideal (RingOfIntegers F) → L → J → F
  c : Ideal (RingOfIntegers F) → L → F
  D : ∀ M : Ideal (RingOfIntegers F),
      Ideal (RingOfIntegers F) → L → Submodule (R M) F
  hden : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ v ∈ s, ∀ i ∈ samples v,
      ∀ d ∈ D M v i, ∀ j, d * T v i j ∈ R M
  hzero : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ v ∈ s, v ≠ M → ∀ i ∈ samples v,
      localMultiple (2 ^ q) (D M v i : Set F) (lift v i)
  hcong : ∀ M : Ideal (RingOfIntegers F), M ∈ s → M.IsMaximal → ∀ i ∈ samples M,
      localMultiple (2 ^ q) (D M M i : Set F) (ξ * c M i - lift M i)
  hres : fp = 0 → ∀ M : Ideal (RingOfIntegers F), M ∈ s → M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (R M : Set F)
        (ξ * (A j - ∑ i ∈ samples M, c M i * T M i j))
  hξ : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → M ∉ s → localMultiple (2 ^ q) (R M : Set F) ξ
  hA : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → M ∉ s → ∀ j, A j ∈ R M

variable {K : Type*} [Field K] {fp : K} {F J : Type} [Field F] [NumberField F]
    {q : ℕ} {R : Ideal (RingOfIntegers F) → Subring F}

def LocalData.X (B : LocalData fp F J q R) : J → F :=
  rawTraceArray B.s B.samples B.ξ B.A B.lift B.T

theorem LocalData.congruent (B : LocalData fp F J q R) (j : J) :
    fp = 0 → ∀ M : Ideal (RingOfIntegers F), M.IsMaximal →
      localMultiple (2 ^ q) (R M : Set F) (B.X j) :=
  rawTraceArray_congruent fp q B.s B.samples B.ξ B.A B.lift B.T B.c R B.D
    B.hden B.hzero B.hcong B.hres B.hξ B.hA j

end Q484.Criterion

import Q484.Arch.GridEvaluation

namespace Q484.Local
open NumberField MvPolynomial Q484.Arch

/-- Specialize U to waveDomain and raw u to raw u.1.1 u.1.2.
The coefficient bounds are uniform in the whole wave index. -/
theorem grid_raw_rows {F I V U : Type*} [Field F] [NumberField F]
    {d t J : ℕ} (S : Finset (Fin d → ℕ))
    (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (idx : I ≃ Fin t × ↥S)
    (jet : U → Fin t → (Fin d → ℕ) → MvPolynomial V F)
    (raw : U → Matrix I I (MvPolynomial V F))
    (hraw : ∀ u, raw u = (polyGridJet S (jet u)).submatrix idx idx)
    (bad : InfinitePlace F → Finset (Fin t)) (a M : InfinitePlace F → ℝ)
    (hm : ∀ l, 0 ≤ M l)
    (full : ∀ (l : InfinitePlace F) u i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      ∀ e, ‖l.embedding ((jet u i k).coeff e)‖ ≤ M l)
    (reg : ∀ (l : InfinitePlace F) u i, i ∉ bad l → ∀ k : Fin d → ℕ,
      (∑ j, k j) ≤ J → ∀ e, ‖l.embedding ((jet u i k).coeff e)‖ ≤ (2 : ℝ) ^ a l) :
    (∀ u (i j : Fin t × ↥S), i.1 ≠ j.1 → raw u (idx.symm i) (idx.symm j) = 0) ∧
    (∀ (l : InfinitePlace F) u e i k n,
      ‖l.embedding ((raw u (idx.symm (i,k)) (idx.symm (i,n))).coeff e)‖ ≤ M l) ∧
    (∀ (l : InfinitePlace F) u e i, i ∉ bad l → ∀ k n,
      ‖l.embedding ((raw u (idx.symm (i,k)) (idx.symm (i,n))).coeff e)‖ ≤ (2 : ℝ) ^ a l) := by
  have he (u : U) (e : V →₀ ℕ) (i j : Fin t × ↥S) :
      (raw u (idx.symm i) (idx.symm j)).coeff e =
        (polyGridJet S (jet u)).map (fun p => p.coeff e) i j := by
    rw [hraw]
    exact congrArg (fun A : Matrix (Fin t × ↥S) (Fin t × ↥S) F => A i j)
      (polyGridJet_reindex S (jet u) idx e)
  refine ⟨?_, ?_, ?_⟩
  · intro u i j hij
    apply MvPolynomial.ext
    intro e
    rw [he]
    simpa using polyGridJet_block S (jet u) e i j hij
  · intro l u e i k n
    rw [he]
    exact polyGridJet_bound S hj (jet u) l.embedding i (hm l) (full l u i) e k n
  · intro l u e i hi k n
    rw [he]
    exact polyGridJet_bound S hj (jet u) l.embedding i (by positivity) (reg l u i hi) e k n

end Q484.Local



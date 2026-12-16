import Q484.PositiveSection.LetterReindex

namespace Q484.PositiveSection
open Q484.MovingCompare Matrix

variable {K X Y S : Type} [Field K] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]

theorem letterReindexOption [NumberField K] (e : Y ≃ X)
    (U : Matrix X X K) (raw : S → Matrix X X K)
    {k : ℕ} {R c W : ℝ}
    (hrank : ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card X : ℝ) * (2*c))
    (hwords : ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List (Option S)),
      (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
      Nonempty (WordSize (n := n) (l := l) x (fun i => Option.elim i 1 raw * U)
        digits W ((2:ℝ)^W))) :
    ((1 - U.submatrix e e).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2*c) ∧
    ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List (Option S)),
      (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
      Nonempty (WordSize (n := n) (l := l) x
        (fun i => Option.elim i 1 (fun s => (raw s).submatrix e e) * U.submatrix e e)
        digits W ((2:ℝ)^W)) := by
  have he (i : Option S) :
      Option.elim i 1 (fun s => (raw s).submatrix e e) = (Option.elim i 1 raw).submatrix e e := by
    cases i with
    | some s => rfl
    | none =>
      change (1 : Matrix Y Y K) = (1 : Matrix X X K).submatrix e e
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
  simp_rw [he]
  exact letterReindexWords e U (fun i => Option.elim i 1 raw) (k := k) (W := W) hrank hwords

end Q484.PositiveSection

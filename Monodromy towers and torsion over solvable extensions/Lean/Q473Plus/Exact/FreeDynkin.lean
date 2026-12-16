import Q473Plus.Exact.FreeSeries
namespace Q473Plus.Exact
open PowerSeries NormedSpace
variable {p : ℕ} [Fact p.Prime]

abbrev TwoLetters (p : ℕ) [Fact p.Prime] := FreeAlgebra ℚ_[p] Bool

def LieLogSeries (p : ℕ) [Fact p.Prime] (f : PowerSeries (TwoLetters p)) : Prop :=
  coeff 0 f = 1 ∧ ∀ n, ∃ u : LiePolynomial ℚ_[p] n,
    logPart p f n = u.eval (FreeAlgebra.ι ℚ_[p] false) (FreeAlgebra.ι ℚ_[p] true)

/-- Reutenauer, Free Lie Algebras, §3.1, (3.1.3) and Cor. 3.3.
Only products of exponentials of the two signed generators are needed. -/
structure FreeLieReferences (p : ℕ) [Fact p.Prime] : Prop where
  inverse : ∀ (a : DynkinLetter) (n : ℕ),
    logPart p (expWordSeries p (FreeAlgebra.ι ℚ_[p] false) (FreeAlgebra.ι ℚ_[p] true)
      (.letter a)) n = if n = 1 then a.eval (FreeAlgebra.ι ℚ_[p] false)
        (FreeAlgebra.ι ℚ_[p] true) else 0
  closed : ∀ f g : PowerSeries (TwoLetters p), LieLogSeries p f → LieLogSeries p g →
    LieLogSeries p (f*g)

theorem free_lie_word (ref : FreeLieReferences p) (a : ExpWord) :
    LieLogSeries p (expWordSeries p (FreeAlgebra.ι ℚ_[p] false) (FreeAlgebra.ι ℚ_[p] true) a) := by
  induction a with
  | letter a =>
    refine ⟨constant_word _ _ _,?_⟩
    intro n
    rw [ref.inverse]
    by_cases h : n = 1
    · subst n; exact ⟨.generator a,by simp [LiePolynomial.eval]⟩
    · exact ⟨.zero n,by simp [h,LiePolynomial.eval]⟩
  | mul a b ha hb => exact ref.closed _ _ ha hb

theorem free_dynkin {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    [Module ℤ_[p] A] [CompleteSpace A] (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (br : ∀ x y, B x y = x*y-y*x)
    (ref : FreeLieReferences p) : formalDynkin hr B := by
  apply dynkin_of_projection hr B
  intro a x y n hn
  apply log_projection B br a x y n hn
  apply transport_free_log
  unfold FreeLog
  rw [raw_log_part]
  exact (free_lie_word ref a).2 n
end Q473Plus.Exact

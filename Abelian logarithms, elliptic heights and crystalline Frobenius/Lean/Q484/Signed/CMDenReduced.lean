import Q484.Signed.CMUnitDen
import Q484.Signed.CMDenBound

namespace Q484.Signed
open Polynomial

variable (q : ℕ) [Fact q.Prime]

def cmIntegralAt (P : ℚ[X]) : Prop := ∀ i, padicNorm q (P.coeff i) ≤ 1

theorem cm_den_reduced (A B U V : ℚ[X]) (ha : A.Monic) (hb : B.degree < A.degree)
    (bez : U*A + V*B = 1) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ x d : ℚ, d ≠ 0 →
      max 1 (padicNorm q x) * padicNorm q d ^ 2 = 1 →
      (cmIntegralAt q A ∧ cmIntegralAt q B ∧ cmIntegralAt q U ∧ cmIntegralAt q V ∨
        padicNorm q d < ε) →
      max (padicNorm q (d^(2*A.natDegree)*A.eval x))
        (padicNorm q (d^(2*A.natDegree)*B.eval x)) = 1 := by
  obtain ⟨ε,hε,small⟩ := cm_den_bound q A B ha hb
  refine ⟨min ε 1,lt_min hε zero_lt_one,?_⟩
  intro x d hd eq cases'
  have dn := padicNorm.nonneg (p := q) d
  have bound : padicNorm q d ^ 2 ≤ 1 := by
    exact (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)).trans_eq eq
  have ld : padicNorm q d ≤ 1 := by nlinarith
  let a := x*d^2
  have ax : a/d^2 = x := mul_div_cancel_right₀ _ (pow_ne_zero _ hd)
  have ea : padicNorm q a = padicNorm q x * padicNorm q d ^ 2 := by
    rw [show a = x*d^2 from rfl,padicNorm.mul,pow_two d,padicNorm.mul,pow_two]
  rw [max_mul_of_nonneg _ _ (sq_nonneg _),one_mul,← ea] at eq
  have ba := (max_le_iff.mp eq.le).2
  rcases ld.eq_or_lt with h | h
  · rcases cases' with ⟨hA,hB,hU,hV⟩ | he
    · simpa only [ax] using cm_unit_den q A B U V a d A.natDegree bez hA hB hU hV ba h
    · exact (h.not_lt (lt_min_iff.mp he).2).elim
  have hu : padicNorm q a = 1 := by
    rcases max_choice (padicNorm q d ^ 2) (padicNorm q a) with e | e
    · have := e.symm.trans eq
      nlinarith
    · exact e.symm.trans eq
  have both : padicNorm q (d^(2*A.natDegree)*A.eval (a/d^2)) = 1 ∧
      padicNorm q (d^(2*A.natDegree)*B.eval (a/d^2)) ≤ 1 := by
    rcases cases' with ⟨hA,hB,_,_⟩ | he
    · exact cm_den_integral q A B ha hb hA hB a d hu hd h
    · exact small a d hu hd (lt_min_iff.mp he).1
  rw [ax] at both
  rw [both.1,max_eq_left both.2]

end Q484.Signed

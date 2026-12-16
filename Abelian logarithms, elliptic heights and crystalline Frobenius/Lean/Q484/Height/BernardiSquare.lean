import Q484.Height.BernardiDenom

namespace Q484.Height
open WeierstrassCurve

theorem bernardi_pole_balance (W : WeierstrassCurve.Affine ℚ) {x y : ℚ}
    (P : W.Equation x y) (v : AddValuation ℚ (WithTop ℤ))
    (h₁ : 0 ≤ v W.a₁) (h₂ : 0 ≤ v W.a₂) (h₃ : 0 ≤ v W.a₃)
    (h₄ : 0 ≤ v W.a₄) (h₆ : 0 ≤ v W.a₆) (hx : v x < 0) :
    v y + v y = v x + v x + v x := by
  have coeff {c z : ℚ} (hc : 0 ≤ v c) : v z ≤ v (c*z) := by
    rw [v.map_mul]
    exact le_add_of_nonneg_left hc
  have small : v x + v x ≤ v x := add_le_of_nonpos_right hx.le
  have lt : v x + v x + v x < v x + v x := by
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hx)
    rw [← ha] at hx ⊢
    norm_cast at hx ⊢
    omega
  have rhs : v (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆) = v x + v x + v x := by
    have a : v (x^3) = v x + v x + v x := by rw [pow_succ, sq, v.map_mul, v.map_mul]
    have b : v x + v x ≤ v (W.a₂*x^2) := by
      exact (show v x + v x = v (x^2) by rw [sq, v.map_mul]).le.trans (coeff h₂)
    have c := v.map_add_eq_of_lt_left (a.trans_lt (lt.trans_le b))
    have d := v.map_add_eq_of_lt_left ((c.trans a).trans_lt
      (lt.trans_le (small.trans (coeff (z := x) h₄))))
    exact (v.map_add_eq_of_lt_left ((d.trans (c.trans a)).trans_lt
      (lt.trans_le (small.trans (hx.le.trans h₆))))).trans (d.trans (c.trans a))
  rw [← (W.equation_iff x y).mp P] at rhs
  have ylt : v y < v x := by
    by_contra! h
    apply lt.not_ge
    rw [← rhs]
    apply v.map_le_add _ (small.trans (h.trans (coeff h₃)))
    apply v.map_le_add
    · rw [sq,v.map_mul]
      exact add_le_add h h
    · rw [v.map_mul]
      exact add_le_add (coeff h₁) h
  have t : v y + v y < v x + v y := by
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hx)
    obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ylt)
    rw [← ha,← hb] at ylt ⊢
    norm_cast at ylt ⊢
    omega
  have u : v y + v y < v (W.a₁*x*y) := by
    rw [v.map_mul]
    exact t.trans_le (add_le_add (coeff h₁) le_rfl)
  have a : v (y^2) = v y + v y := by rw [sq,v.map_mul]
  have b := (v.map_add_eq_of_lt_left (a.trans_lt u)).trans a
  have c : v y + v y < v (W.a₃*y) :=
    t.trans_le ((add_le_of_nonpos_left hx.le).trans (coeff h₃))
  rw [v.map_add_eq_of_lt_left (b.trans_lt c), b] at rhs
  exact rhs

theorem bernardi_square_of_integral (W : WeierstrassCurve.Affine ℚ) {x y : ℚ}
    (P : W.Equation x y)
    (h₁ : ∀ (p : ℕ) [Fact p.Prime], 0 ≤ bernardiVal p W.a₁)
    (h₂ : ∀ (p : ℕ) [Fact p.Prime], 0 ≤ bernardiVal p W.a₂)
    (h₃ : ∀ (p : ℕ) [Fact p.Prime], 0 ≤ bernardiVal p W.a₃)
    (h₄ : ∀ (p : ℕ) [Fact p.Prime], 0 ≤ bernardiVal p W.a₄)
    (h₆ : ∀ (p : ℕ) [Fact p.Prime], 0 ≤ bernardiVal p W.a₆) :
    ∃ d : ℕ, 0 < d ∧ x.den = d^2 := by
  refine ⟨∏ p ∈ x.den.primeFactors, p ^ (x.den.factorization p / 2), ?_, ?_⟩
  · exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization x.den_nz).trans ?_
  apply Finset.prod_congr rfl
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  letI : Fact p.Prime := ⟨prime⟩
  rw [← pow_mul, Nat.factorization_def _ prime]
  congr 1
  by_cases z : multiplicity p x.den = 0
  · omega
  have nx : x ≠ 0 := by
    intro e
    simp [e] at z
  have h := Rat.num_or_den_zero_padicVal x prime
  have neg : padicValRat p x < 0 := by
    rw [padicValRat_def]
    omega
  have e := bernardi_pole_balance W P (bernardiVal p) (h₁ p) (h₂ p) (h₃ p) (h₄ p)
    (h₆ p) (by rw [bernardiVal_eq p x nx]; exact WithTop.coe_lt_coe.mpr neg)
  rw [bernardiVal_eq p x nx] at e
  have ny : y ≠ 0 := by
    intro ey
    simp [ey, ← WithTop.coe_add] at e
  rw [bernardiVal_eq p y ny] at e
  norm_cast at e
  rw [padicValRat_def p x] at e
  omega

theorem bernardi_square (W : WeierstrassCurve.Affine ℤ) {x y : ℚ}
    (P : (W.map (Int.castRingHom ℚ)).Equation x y) :
    ∃ d : ℕ, 0 < d ∧ x.den = d^2 :=
  bernardi_square_of_integral _ P (fun p _ => bernardiVal_int_nonneg p W.a₁)
    (fun p _ => bernardiVal_int_nonneg p W.a₂) (fun p _ => bernardiVal_int_nonneg p W.a₃)
    (fun p _ => bernardiVal_int_nonneg p W.a₄) (fun p _ => bernardiVal_int_nonneg p W.a₆)

end Q484.Height


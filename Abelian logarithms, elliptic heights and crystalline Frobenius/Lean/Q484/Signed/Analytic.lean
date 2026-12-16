import Q484.Signed.Orders
import Q484.Signed.Series

namespace Q484.Signed
open PowerSeries

/-! Combine §8, lines 3550–3639. The two equalities are cleared reciprocity.
The characteristic order and the arithmetic leading terms still have to be
supplied by the arithmetic comparison. Sprung 7.16 supplies divisibility. -/

theorem signed_analytic_conclusion {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : Fin 2 → PowerSeries L) {F G h d ξ : PowerSeries L} {r : ℕ} {c : L}
    (hr : 0 < r) (hh : h ≠ 0) (hd : d ≠ 0)
    (eF : F * h = f 0 * d) (eG : G * h = f 1 * d)
    (oF : F.order = r) (oG : G.order = r)
    (hc : c ≠ 0) (hdiv : ξ ∣ C c * f 0) (oξ : ξ.order = r)
    (ht : Transcendental K (coeff r F / coeff r G)) :
    (∃ m : ℕ, r ≤ m ∧ (∀ i, (f i).order = m) ∧
      Transcendental K (coeff m (f 0) / coeff m (f 1))) ∧
      AlgebraicIndependent K f := by
  obtain ⟨m, h₀, h₁, he⟩ := cleared_signed_orders hh hd eF eG oF oG
  have hm := signed_order_lower_bound hc hdiv oξ h₀
  have ho : ∀ i, (f i).order = m := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  rw [← he] at ht
  exact ⟨⟨m, hm, ho, ht⟩,
    signed_series_of_order f m (hr.trans_le hm) ho (PowerSeries.order_eq_nat.mp h₁).1 ht⟩

end Q484.Signed

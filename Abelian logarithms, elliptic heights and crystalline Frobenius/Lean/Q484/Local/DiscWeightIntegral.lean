import Q484.Local.DiscJet

namespace Q484.Local
open MvPolynomial

theorem discWeightIntegral {n l : ℕ} {F : Type} [NormedField F]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F)
    (hx : ‖x‖ ≤ 1) (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (k j : Fin l → ℕ) (a : Fin n → ℕ) (e : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) :
    ‖(discWeight h x k j a).coeff e‖ ≤ 1 := by
  let S : Subring F := {
    carrier := {y | ‖y‖ ≤ 1}
    zero_mem' := by change ‖(0 : F)‖ ≤ 1; simp
    one_mem' := by change ‖(1 : F)‖ ≤ 1; simp
    add_mem' := fun {b c} hb hc => (ultra b c).trans (max_le hb hc)
    neg_mem' := by
      intro b hb
      change ‖-b‖ ≤ 1
      rw [norm_neg]
      exact hb
    mul_mem' := by
      intro b c hb hc
      change ‖b * c‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg b) hc).trans hb }
  let y : S := ⟨x, hx⟩
  change ‖(discWeight h (S.subtype y) k j a).coeff e‖ ≤ 1
  rw [← discWeight_map, MvPolynomial.coeff_map]
  exact ((discWeight h y k j a).coeff e).property

end Q484.Local

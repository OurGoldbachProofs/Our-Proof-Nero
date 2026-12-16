import Q484.Local.DiscGauss
import Q484.Local.DiscFubini
import Q484.Local.DiscDouble

namespace Q484.Local
open MvPolynomial

variable {n l : ℕ} {F : Type} [NormedField F] [CompleteSpace F]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F)
    (v : Fin n → F) (P : (Fin l → ℕ) → F) (j : Fin l → ℕ)

theorem discPrecision (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (A J : ℕ) (hj : (∑ i, j i) ≤ J) {M δ : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hx : ‖x‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ δ/2)
    (hP : ∀ k, ‖P k‖ * δ ^ (∑ i, k i) ≤ M)
    {value : F} (ht : HasSum (fun k => P k *
      (∏ i, (X i + C (discOffset h x v i)) ^ k i).coeff
        (Finsupp.equivFunOnFinite.symm j)) value) :
    ‖eval (discParameter v) (discJet h x A J P j) - value‖ ≤
      M / δ ^ J * (1/2 : ℝ) ^ (A + 1) := by
  have hm := (mul_nonneg (norm_nonneg _) (pow_nonneg hd.le _)).trans (hP 0)
  have hs := discDouble h x v P j ultra hd hd1 (half_pos hd) (half_lt_self hd) hx hv hP
  have he := discFubini h x v P j hs ht
  have hg := discGauss h x v P j ultra hx
    (fun i => (hv i).trans ((half_le_self hd.le).trans hd1)) hm hd hd1 hP
  have hb := discJet_tail h x v P j ultra A J hj
    (div_nonneg hm (pow_nonneg hd.le _)) (half_pos hd).le (half_lt_self hd) hv hg he
  rw [show δ / 2 / δ = (1 / 2 : ℝ) by field_simp] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hm (pow_pos hd _) (pow_le_pow_of_le_one hd.le hd1 hj))
    (by positivity))

end Q484.Local

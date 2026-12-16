import Q484.Signed.CMVeloGroup

namespace Q484.Signed
open WeierstrassCurve.Affine
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} (H : AddSubgroup W.Point) [Fintype H]

noncomputable def veloConstant (C : K) : K :=
  (∑ T ∈ (Finset.univ : Finset H).erase 0, sigmaPointX (T : W.Point)) - C / 2

set_option maxHeartbeats 900000 in
theorem sigma_velo_point (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (C l a b z : K) (hl : l ≠ 0)
    (h : W.Nonsingular a b)
    (hne : ∀ T : H, T ≠ 0 → a ≠ sigmaPointX (T : W.Point))
    (hp : -2 * l^2 * z + 2 * (Fintype.card H : K) * a -
      (∑ T ∈ (Finset.univ : Finset H).erase 0,
        let t := sigmaPointX (T : W.Point)
        (2 * (3*a^2 + 2*W.a₂*a + W.a₄) * (a - t) - 4*b^2)/(a - t)^2) = C) :
    (veloA H (veloConstant H C)).eval a / (veloB H l).eval a = z := by
  have hx (t : veloXs H) : a ≠ t.val := by
    obtain ⟨P,hP,e⟩ := Finset.mem_image.mp t.property
    rw [← e]
    exact hne P (Finset.mem_erase.mp hP).1
  rw [← sigma_velo_group H h1 h3 _ _ _ hx, div_eq_iff (pow_ne_zero 2 hl)]
  have hb : b^2 = veloCubic W a := by
    simpa only [h1,h3,zero_mul,add_zero,veloCubic] using (equation_iff ..).mp h.1
  let s := (Finset.univ : Finset H).erase 0
  let D := fun T : H =>
    let t := sigmaPointX (T : W.Point)
    (2 * veloSlope W a * (a-t) - 4*veloCubic W a)/(a-t)^2
  rw [hb] at hp
  change -2*l^2*z + 2*(Fintype.card H : K)*a - (∑ T ∈ s, D T) = C at hp
  have he (T : H) :
      (2*veloSlope W a*(a-sigmaPointX (T : W.Point))-4*veloCubic W a)/
        (2*(a-sigmaPointX (T : W.Point))^2) = D T / 2 := by
    dsimp [D]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hc : (s.card : K) = (Fintype.card H : K) - 1 := by
    rw [show s.card = Fintype.card H - 1 by simp [s, Finset.card_erase_of_mem],
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  simp only [he, veloConstant, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_div]
  rw [show (((Finset.univ : Finset H).erase 0).card : K) = _ from hc]
  linear_combination hp / 2
end Q484.Signed

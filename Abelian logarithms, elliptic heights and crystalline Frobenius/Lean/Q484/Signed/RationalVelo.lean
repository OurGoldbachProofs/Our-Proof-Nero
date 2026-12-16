import Q484.Signed.RationalPencil
import Q484.Signed.SigmaVeloDegree

namespace Q484.Signed
open Polynomial

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

theorem sigma_velo_rational (t : ι → K) (e : ι → ℕ) (c : K) (u w : ι → K) (l : K)
    (ht : Function.Injective t)
    (he : ∀ i, (e i = 1 ∧ u i ≠ 0 ∧ w i = 0) ∨ (e i = 2 ∧ w i ≠ 0))
    (hl : l ≠ 0) (s : Set ℚ) (hs : s.Infinite) (hp : ∀ x ∈ s, ∀ i, (x : K) ≠ t i)
    (hr : ∀ x ∈ s, ∃ y : ℚ, ((x : K)+c+∑ i, (u i/((x : K)-t i)+w i/((x : K)-t i)^e i))/l^2 =
      (y : K)) :
    ∃ a b : ℚ[X], a.Monic ∧ IsCoprime a b ∧ a.natDegree = 1 + ∑ i, e i ∧
      b.natDegree < a.natDegree ∧ b ≠ 0 ∧ a.map (algebraMap ℚ K) = sigmaVeloA t e c u w ∧
      b.map (algebraMap ℚ K) = sigmaVeloB t e l ∧ ∀ x : ℚ, (∀ i, (x : K) ≠ t i) →
      b.eval x ≠ 0 ∧ ((a.eval x / b.eval x : ℚ) : K) =
        ((x : K)+c+∑ i, (u i/((x : K)-t i)+w i/((x : K)-t i)^e i))/l^2 := by
  have pos (i : ι) : 0 < e i := by rcases he i with h | h <;> omega
  have nz (x : ℚ) (hx : ∀ i, (x : K) ≠ t i) : (sigmaVeloB t e l).eval (x : K) ≠ 0 := by
    change evalRingHom (x : K) (sigmaVeloB t e l) ≠ 0
    simp only [sigmaVeloB, map_mul, map_prod, map_pow, map_sub, coe_evalRingHom, eval_X, eval_C]
    exact mul_ne_zero (pow_ne_zero _ hl) (Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (sub_ne_zero.mpr (hx i)))
  have hB : sigmaVeloB t e l ≠ 0 := by
    obtain ⟨x, hx⟩ := hs.nonempty
    intro h
    exact nz x (hp x hx) (by rw [h, eval_zero])
  have hc := sigma_velo_coprime t e c u w l ht he hl
  obtain ⟨hm, hd, hlt⟩ := sigma_velo_degree t e c u w l
  obtain ⟨a, b, ha, hb⟩ := rational_pencil_descent _ _ hB hc hm (hs.mono (by
    intro x hx
    obtain ⟨y, hy⟩ := hr x hx
    exact ⟨y, (sigma_velo_eval t e c u w l x (hp x hx) pos).trans hy⟩))
  rw [← ha] at hm hd
  rw [← ha, ← hb] at hc hlt
  rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective] at hd
  simp only [natDegree_map_eq_of_injective (algebraMap ℚ K).injective] at hlt
  refine ⟨a, b, ?_, ?_, hd, hlt, ?_, ha, hb, ?_⟩
  · change a.leadingCoeff = 1
    apply (algebraMap ℚ K).injective
    rw [← leadingCoeff_map_of_injective (algebraMap ℚ K).injective, hm.leadingCoeff, map_one]
  · exact rational_pencil_coprime a b hc
  · intro h
    exact hB (by rw [← hb, h, Polynomial.map_zero])
  · intro x hx
    have ev (f : ℚ[X]) : (f.map (algebraMap ℚ K)).eval (x : K) = ((f.eval x : ℚ) : K) := by
      have h : (f.map (algebraMap ℚ K)).eval (algebraMap ℚ K x) =
          algebraMap ℚ K (f.eval x) := by rw [eval_map_apply]
      simpa using h
    have hn := nz x hx
    have hv := sigma_velo_eval t e c u w l x hx pos
    rw [← hb, ev] at hn
    rw [← ha, ← hb, ev, ev] at hv
    exact ⟨fun h => hn (by rw [h, Rat.cast_zero]), by rwa [Rat.cast_div]⟩

end Q484.Signed

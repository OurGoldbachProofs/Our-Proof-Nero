import Mathlib

namespace Q473Plus.Surface
open Finset
variable {R : Type*} [CommRing R] {p : ℕ}

/-- An explicit lifting argument valid in a possibly nonsplit quadratic order.
The two hypotheses are exactly unit lifting and invertibility of integers prime to p. -/
theorem unit_lte (hp : Odd p)
    (liftUnit : ∀ x y : R, (p : R) ∣ x-y → IsUnit y → IsUnit x)
    (integerUnit : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : R))
    (x : R) (h : ∃ u : R, IsUnit u ∧ x-1 = p*u)
    {j : ℕ} (hj : ¬ p ∣ j) (k : ℕ) :
    ∃ u : R, IsUnit u ∧ x^(j*p^k)-1 = (p : R)^(k+1)*u := by
  induction k with
  | zero =>
    obtain ⟨u,hu,hx⟩ := h
    let S := ∑ i ∈ range j, x^i * (1 : R)^(j-1-i)
    have hS : IsUnit S := by
      apply liftUnit S j _ (integerUnit j hj)
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
      have he : Ideal.Quotient.mk (Ideal.span {(p : R)}) x =
          Ideal.Quotient.mk (Ideal.span {(p : R)}) 1 :=
        Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨u,hx⟩)
      unfold S
      rw [RingHom.map_geom_sum₂,he,geom_sum₂_self]
      simp
    refine ⟨S*u,hS.mul hu,?_⟩
    have e : S*(x-1) = x^j-1 := by simpa [S] using geom_sum₂_mul x (1 : R) j
    rw [pow_zero,mul_one,pow_one,← e,hx]
    ring
  | succ k ih =>
    obtain ⟨u,hu,hx⟩ := ih
    let y := x^(j*p^k)
    have he : y = 1 + p*((p : R)^k*u) := by
      unfold y
      rw [pow_succ] at hx
      linear_combination hx
    let S := ∑ i ∈ range p, y^i * (1 : R)^(p-1-i)
    have hd : (p : R)^2 ∣ S-p := by
      unfold S
      rw [he]
      simpa only [one_pow,mul_one] using
        odd_sq_dvd_geom_sum₂_sub (1 : R) ((p : R)^k*u) hp
    obtain ⟨z,hz⟩ := hd
    have hz' : IsUnit (1+(p : R)*z) :=
      liftUnit _ 1 ⟨z,by ring⟩ isUnit_one
    refine ⟨(1+(p : R)*z)*u,hz'.mul hu,?_⟩
    have e : S*(y-1) = y^p-1 := by simpa [S] using geom_sum₂_mul y (1 : R) p
    have hs : S = p*(1+(p : R)*z) := by linear_combination hz
    rw [pow_succ p k,← mul_assoc j,pow_mul,← e,hs,show y-1 = (p : R)^(k+1)*u from hx,
      pow_succ (p : R) (k+1)]
    ring

end Q473Plus.Surface

import Q473Plus.Surface.AdelicQuadratic

namespace Q473Plus.Surface
open QuadraticAlgebra

variable {p q : ℕ} [Fact p.Prime] {D : ℤ_[p]}

theorem quadPowerUnits (hp : 5 ≤ p) (hd : ¬ IsSquare (PadicInt.toZMod D))
    (hq : 2 ≤ q) (x : quadOrder D) (ho : orderOf (quadReduce D x) = 2^q-1)
    (hn : x^(p+1) = 1) (h : ℕ) :
    IsUnit (x^(2^h)).re ∧ IsUnit (x^(2^h)).im := by
  let _ : Fact (¬ IsSquare (PadicInt.toZMod D)) := ⟨hd⟩
  have n : (quadReduce D x)^(p+1) = 1 := by rw [← map_pow,hn,map_one]
  obtain ⟨pos,neg⟩ := power_not_eigen hq ho n h
  rw [← map_pow,← quadFrob hp D hd] at pos neg
  constructor
  · by_contra bad
    have e : (x^(2^h)).re ∈ IsLocalRing.maximalIdeal ℤ_[p] := bad
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker] at e
    apply neg
    ext <;> simp [quadReduce,e,-star_pow]
  · by_contra bad
    have e : (x^(2^h)).im ∈ IsLocalRing.maximalIdeal ℤ_[p] := bad
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker] at e
    apply pos
    ext <;> simp [quadReduce,e,-star_pow]

theorem quadRatioImUnit (hp : 5 ≤ p) (hd : ¬ IsSquare (PadicInt.toZMod D))
    (hq : 2 ≤ q) (x : quadOrder D) (ho : orderOf (quadReduce D x) = 2^q-1)
    (hn : x^(p+1) = 1) (a h : ℕ) (miss : ¬ h ≡ a [MOD q]) :
    IsUnit (x^(2^a) * star (x^(2^h))).im := by
  let _ : Fact (¬ IsSquare (PadicInt.toZMod D)) := ⟨hd⟩
  have n : (quadReduce D x)^(p+1) = 1 := by rw [← map_pow,hn,map_one]
  let z := x^(2^a) * star (x^(2^h))
  have e : quadReduce D z = (quadReduce D x)^(2^a) / (quadReduce D x)^(2^h) := by
    have u := power_norm n h
    have nz : (quadReduce D x)^(2^h) ≠ 0 := by
      intro he
      rw [he,mul_zero] at u
      exact zero_ne_one u
    unfold z
    rw [map_mul,quadFrob hp D hd,map_pow,map_pow,eq_div_iff nz,mul_assoc,u,mul_one]
  by_contra bad
  have b : z.im ∈ IsLocalRing.maximalIdeal ℤ_[p] := bad
  rw [← PadicInt.ker_toZMod,RingHom.mem_ker] at b
  apply miss
  apply (ratio_fixed_iff hq ho n a h).mp
  rw [← e,← quadFrob hp D hd]
  ext <;> simp [quadReduce,b]

end Q473Plus.Surface


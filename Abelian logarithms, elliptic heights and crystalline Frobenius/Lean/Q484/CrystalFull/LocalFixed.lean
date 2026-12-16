import Mathlib

namespace Q484.CrystalFull
open IsLocalRing

variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
    {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing B]

theorem localFixed_nat (j : B →+* K)
    (bounded : ∀ (b : B) (q : ℚ_[p]), j b = algebraMap ℚ_[p] K q → ‖q‖ ≤ 1)
    (b : B) (q : ℚ_[p]) (hq : j b = algebraMap ℚ_[p] K q) :
    ∃ n : ℕ, b - n ∈ maximalIdeal B := by
  let z : ℤ_[p] := ⟨q, bounded b q hq⟩
  let n := (PadicInt.toZMod z).val
  have hn : PadicInt.toZMod (z - (n : ℤ_[p])) = 0 := by
    rw [map_sub, map_natCast, show (n : ZMod p) = PadicInt.toZMod z from
      ZMod.natCast_zmod_val _, sub_self]
  refine ⟨n, (mem_maximalIdeal _).mpr ?_⟩
  intro hu
  obtain ⟨u,hu⟩ := hu
  have hmul : (q - (n : ℚ_[p])) * (q - (n : ℚ_[p]))⁻¹ = 1 := by
    apply (algebraMap ℚ_[p] K).injective
    have e : algebraMap ℚ_[p] K (q - (n : ℚ_[p])) = j u := by
      rw [hu, map_sub, map_sub, map_natCast, map_natCast, hq]
    rw [map_mul, map_inv₀, e, mul_inv_cancel₀ (u.isUnit.map j).ne_zero, map_one]
  have hi : j (↑(u⁻¹) : B) = algebraMap ℚ_[p] K (q - (n : ℚ_[p]))⁻¹ := by
    apply mul_left_cancel₀ (u.isUnit.map j).ne_zero
    rw [← map_mul, Units.mul_inv, map_one]
    rw [hu, map_sub, map_natCast, hq, ← map_natCast (algebraMap ℚ_[p] K),
      ← map_sub, ← map_mul, hmul, map_one]
  let w : ℤ_[p] := ⟨(q - (n : ℚ_[p]))⁻¹, bounded _ _ hi⟩
  have he : (z - (n : ℤ_[p])) * w = 1 := by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [map_mul, map_sub, map_natCast, map_one]
    exact hmul
  have h := congrArg PadicInt.toZMod he
  rw [map_mul, hn, zero_mul, map_one] at h
  exact zero_ne_one h

theorem localFixed_subsingleton [IsGalois ℚ_[p] K] [Algebra A B]
    (P : Ideal A) [(maximalIdeal B).LiesOver P]
    (j : B →+* K)
    (bounded : ∀ (b : B) (q : ℚ_[p]), j b = algebraMap ℚ_[p] K q → ‖q‖ ≤ 1)
    (fixed : ∀ (a : A) (g : K ≃ₐ[ℚ_[p]] K),
      g (j (algebraMap A B a)) = j (algebraMap A B a)) :
    Subsingleton ((A ⧸ P) →+* ResidueField B) := by
  refine ⟨fun f g => RingHom.ext fun x => ?_⟩
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hfix : j (algebraMap A B a) ∈ Set.range (algebraMap ℚ_[p] K) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fixed a)
  obtain ⟨q,hq⟩ := hfix
  obtain ⟨n,hn⟩ := localFixed_nat p j bounded _ q hq.symm
  have he : a - (n : A) ∈ P := by
    obtain ⟨h⟩ := (inferInstance : (maximalIdeal B).LiesOver P)
    first | rw [h] | rw [← h]
    change algebraMap A B (a - (n : A)) ∈ maximalIdeal B
    rwa [map_sub,map_natCast]
  have eq : Ideal.Quotient.mk P (a - (n : A)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
  rw [map_sub,map_natCast,sub_eq_zero] at eq
  rw [eq,map_natCast,map_natCast]

end Q484.CrystalFull

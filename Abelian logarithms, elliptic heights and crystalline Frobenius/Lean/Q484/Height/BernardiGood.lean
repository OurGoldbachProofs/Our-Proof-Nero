import Q484.Height.BernardiIntModel

namespace Q484.Height
open WeierstrassCurve IsLocalRing

local instance bernardiGoodPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem bernardi_integral_ordinate (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve.Affine ℤ)
    {x y : ℚ} (eq : (W.map (Int.castRingHom ℚ)).Equation x y)
    (hx : 0 ≤ bernardiVal p x) : 0 ≤ bernardiVal p y := by
  let v := bernardiVal p
  by_contra! hn
  have lt : v y + v y < v y := by
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hn)
    change (a : WithTop ℤ) = v y at ha
    change v y < 0 at hn
    rw [← ha] at hn ⊢
    norm_cast at hn ⊢
    omega
  let E := W.map (Int.castRingHom ℚ)
  have h₁ : 0 ≤ v E.a₁ := bernardiVal_int_nonneg p W.a₁
  have h₂ : 0 ≤ v E.a₂ := bernardiVal_int_nonneg p W.a₂
  have h₃ : 0 ≤ v E.a₃ := bernardiVal_int_nonneg p W.a₃
  have h₄ : 0 ≤ v E.a₄ := bernardiVal_int_nonneg p W.a₄
  have h₆ : 0 ≤ v E.a₆ := bernardiVal_int_nonneg p W.a₆
  have hsq : v (y^2) = v y + v y := by rw [sq,v.map_mul]
  have hxy : v y ≤ v (E.a₁*x*y) := by
    rw [v.map_mul,v.map_mul]
    exact le_add_of_nonneg_left (add_nonneg h₁ hx)
  have hy : v y ≤ v (E.a₃*y) := by rw [v.map_mul]; exact le_add_of_nonneg_left h₃
  have left := (v.map_add_eq_of_lt_left (hsq.trans_lt (lt.trans_le hxy))).trans hsq
  have full := (v.map_add_eq_of_lt_left (left.trans_lt (lt.trans_le hy))).trans left
  rw [(E.equation_iff x y).mp eq] at full
  apply (lt.trans hn).not_ge
  rw [← full]
  apply v.map_le_add _ h₆
  apply v.map_le_add _ (by rw [v.map_mul]; exact add_nonneg h₄ hx)
  apply v.map_le_add
  · rw [pow_succ, sq, v.map_mul, v.map_mul]
    exact add_nonneg (add_nonneg hx hx) hx
  · rw [v.map_mul,sq,v.map_mul]
    exact add_nonneg h₂ (add_nonneg hx hx)

theorem bernardi_good_unit (p : ℕ) [Fact p.Prime] (d : ℤ) (hd : (d : ZMod p) ≠ 0) :
    IsUnit (d : bernardiValRing p) := by
  have nd : d ≠ 0 := by intro e; simp [e] at hd
  have h : ¬(p : ℤ) ∣ d := by rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra hn
  have hm : (d : bernardiValRing p) ∈ maximalIdeal (bernardiValRing p) := hn
  have hl := (Valuation.mem_maximalIdeal_iff ℚ (AddValuation.toValuation (bernardiVal p)) (a := (d : bernardiValRing p))).mp hm
  change 0 < bernardiVal p (bernardiValIncl p (d : bernardiValRing p)) at hl
  rw [map_intCast, bernardiVal_eq p _ (by exact_mod_cast nd), padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd h] at hl
  simp at hl

theorem bernardi_good_residue (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve.Affine ℤ)
    (good : (W.map (Int.castRingHom (ZMod p))).IsElliptic) :
    ((W.map (Int.castRingHom (bernardiValRing p))).map
      (residue (bernardiValRing p))).IsElliptic := by
  let := good
  have h := (W.map (Int.castRingHom (ZMod p))).isUnit_Δ.ne_zero
  simp only [Affine.map, map_Δ, Int.coe_castRingHom] at h
  constructor
  simp only [Affine.map, map_Δ, Int.coe_castRingHom]
  exact (bernardi_good_unit p W.Δ h).map _

theorem bernardi_good {G : Type*} [AddCommGroup G]
    (W : WeierstrassCurve.Affine ℤ) (x y : G → ℚ) (bad : Set Nat.Primes)
    (eq : ∀ A, A ≠ 0 → (W.map (Int.castRingHom ℚ)).Equation (x A) (y A))
    (good : ∀ p : Nat.Primes, p ∉ bad → (W.map (Int.castRingHom (ZMod p.val))).IsElliptic)
    (pole : ∀ p : Nat.Primes, p ∈ bad → ∀ A, A ≠ 0 → bernardiVal p.val (x A) < 0) :
    BernardiIntSmooth W x y := by
  intro p A ha hx
  have hg : p ∉ bad := fun hp => (pole p hp A ha).not_ge hx
  let := bernardi_good_residue p.val W (good p hg)
  obtain ⟨a,ea⟩ := (bernardiValRing_range p.val _).mpr hx
  obtain ⟨b,eb⟩ := (bernardiValRing_range p.val _).mpr
    (bernardi_integral_ordinate p.val W (eq A ha) hx)
  refine ⟨a,b,ea,eb,?_⟩
  let E := W.map (Int.castRingHom (bernardiValRing p.val))
  have he : E.Equation a b := by
    rw [Affine.equation_iff]
    apply bernardiValIncl_injective p.val
    simp only [map_add,map_mul,map_pow,ea,eb,E,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,
      map_a₆,Int.coe_castRingHom,map_intCast]
    exact ((W.map (Int.castRingHom ℚ)).equation_iff _ _).mp (eq A ha)
  apply (E.map (residue (bernardiValRing p.val))).equation_iff_nonsingular.mp
  rw [Affine.equation_iff] at he ⊢
  simpa only [map_add,map_mul,map_pow,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆]
    using congrArg (residue (bernardiValRing p.val)) he

end Q484.Height


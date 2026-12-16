import Q473Plus.Surface.AdelicSelection
import Q473Plus.Surface.Periods

namespace Q473Plus.Surface

variable {p q : ℕ} {k : Type*} [Field k]

theorem selected_divides (hp : selectedPrime q p) :
    (2^q-1 : ℕ) ∣ p+1 ∧ (2^q-1 : ℕ) ∣ p^2-1 := by
  have hd : (2^q-1 : ℕ) ∣ p+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [hp.2.2]
  refine ⟨hd,?_⟩
  have h := hp.1
  have e : p^2-1 = (p+1)*(p-1) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel,
      show (a+1)^2 = (a+1+1)*a+1 by ring,Nat.add_sub_cancel]
  rw [e]
  exact dvd_mul_of_dvd_left hd _

theorem selected_root [Finite k] (hp : selectedPrime q p) (card : Nat.card k = p^2) :
    ∃ u : k, orderOf u = 2^q-1 ∧ u^(p+1) = 1 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have size : orderOf g = p^2-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_units,card]
  have divides : 2^q-1 ∣ orderOf g := by rw [size]; exact (selected_divides hp).2
  let w := g ^ (orderOf g / (2^q-1))
  have hw : orderOf (w : k) = 2^q-1 := by
    rw [orderOf_units]
    exact orderOf_pow_orderOf_div (orderOf_pos g).ne' divides
  refine ⟨w,hw,?_⟩
  rw [← orderOf_dvd_iff_pow_eq_one,hw]
  exact (selected_divides hp).1

theorem power_four_ne_one (hq : 2 ≤ q) {u : k} (hu : orderOf u = 2^q-1) (h : ℕ) :
    (u ^ (2 ^ h))^4 ≠ 1 := by
  rw [ne_eq,← pow_mul,show 2^h * 4 = 2^(h+2) by rw [pow_add]; rfl,
    ← orderOf_dvd_iff_pow_eq_one,hu,Nat.dvd_iff_mod_eq_zero,power_mod_mersenne hq]
  exact (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))

theorem power_norm {u : k} (hu : u^(p+1) = 1) (h : ℕ) :
    (u ^ (2^h))^p * (u ^ (2^h)) = 1 := by
  rw [← pow_succ, pow_right_comm, hu, one_pow]

/-- Neither Frobenius eigenspace contains a doubled power, even for h = 0. -/
theorem power_not_eigen (hq : 2 ≤ q) {u : k} (hu : orderOf u = 2^q-1)
    (norm : u^(p+1) = 1) (h : ℕ) :
    (u^(2^h))^p ≠ u^(2^h) ∧ (u^(2^h))^p ≠ -(u^(2^h)) := by
  have n := power_norm norm h
  have hn := power_four_ne_one hq hu h
  constructor
  · intro e
    rw [e,← sq] at n
    exact hn (by rw [show 4 = 2*2 by decide,pow_mul,n,one_pow])
  · intro e
    rw [e,neg_mul,← sq,neg_eq_iff_eq_neg] at n
    exact hn (by rw [show 4 = 2*2 by decide,pow_mul,n]; simp)

theorem power_coefficients (hq : 2 ≤ q) {u : k} (hu : orderOf u = 2^q-1)
    (norm : u^(p+1) = 1) (h : ℕ) {x y ω : k}
    (hx : x^p = x) (hy : y^p = y) (hw : ω^p = -ω) (e : u^(2^h) = x + y*ω) :
    x ≠ 0 ∧ y ≠ 0 := by
  obtain ⟨pos,neg⟩ := power_not_eigen hq hu norm h
  rw [e] at pos neg
  constructor
  · intro ex
    apply neg
    simp [ex,mul_pow,hy,hw]
  · intro ey
    apply pos
    simp [ey,hx]

theorem power_ratio [Fact p.Prime] [CharP k p] (hq : 2 ≤ q)
    {u : k} (hu : orderOf u = 2^q-1) (norm : u^(p+1) = 1) (a : ℕ) :
    1 + (u^(2^a))⁻¹ ≠ 0 ∧
      (1 + (u^(2^a))⁻¹)^p / (1 + (u^(2^a))⁻¹) = u^(2^a) := by
  have hn := power_norm norm a
  have hne : u^(2^a) ≠ 0 := by intro h; rw [h,mul_zero] at hn; exact zero_ne_one hn
  have e : (u^(2^a))^p = (u^(2^a))⁻¹ := by
    calc
      _ = (u^(2^a))^p * (u^(2^a) * (u^(2^a))⁻¹) := by rw [mul_inv_cancel₀ hne,mul_one]
      _ = _ := by rw [← mul_assoc,hn,one_mul]
  have hv : 1 + (u^(2^a))⁻¹ ≠ 0 := by
    intro h
    have eq : (u^(2^a))⁻¹ = -1 := eq_neg_of_add_eq_zero_right h
    exact (power_not_eigen hq hu norm a).1 (by rw [e,eq]; simpa using (congrArg Inv.inv eq).symm)
  refine ⟨hv,(div_eq_iff hv).mpr ?_⟩
  rw [add_pow_char,one_pow,inv_pow,e,inv_inv,mul_add,mul_one,mul_inv_cancel₀ hne,add_comm]

theorem power_match (hq : 2 ≤ q) {u : k} (hu : orderOf u = 2^q-1)
    (norm : u^(p+1) = 1) (a h : ℕ) :
    u^(2^a) = u^(2^h) ↔ h ≡ a [MOD q] := by
  have hf : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.mpr ⟨p+1,by omega,norm⟩
  rw [eq_comm,hf.pow_eq_pow_iff_modEq,hu,mersenne_iff hq]

theorem ratio_fixed_iff (hq : 2 ≤ q) {u : k} (hu : orderOf u = 2^q-1)
    (norm : u^(p+1) = 1) (a h : ℕ) :
    (u^(2^a) / u^(2^h))^p = u^(2^a) / u^(2^h) ↔ h ≡ a [MOD q] := by
  have hn : u^(2^h) ≠ 0 := by
    intro e
    have n := power_norm norm h
    rw [e,mul_zero] at n
    exact zero_ne_one n
  constructor
  · intro e
    have n : (u^(2^a) / u^(2^h))^p * (u^(2^a) / u^(2^h)) = 1 := by
      rw [div_pow,div_mul_div_comm,power_norm norm a,power_norm norm h,div_one]
    rw [e,← sq,div_pow,div_eq_iff (pow_ne_zero 2 hn),one_mul,← pow_mul,← pow_mul,
      ← pow_succ,← pow_succ] at n
    exact Nat.ModEq.add_right_cancel' 1 ((power_match hq hu norm (a+1) (h+1)).mp n)
  · intro e
    rw [(power_match hq hu norm a h).mpr e,div_self hn,one_pow]

theorem ratio_omega_nonzero (hq : 2 ≤ q) {u : k} (hu : orderOf u = 2^q-1)
    (norm : u^(p+1) = 1) (a h : ℕ) (miss : ¬ h ≡ a [MOD q]) {x y ω : k}
    (hx : x^p = x) (e : u^(2^a) / u^(2^h) = x + y*ω) : y ≠ 0 := by
  intro hy
  apply miss
  apply (ratio_fixed_iff hq hu norm a h).mp
  simp [e,hy,hx]

end Q473Plus.Surface

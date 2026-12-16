import Mathlib

namespace Q484.Mixed

theorem powerGraph {G F : Type*} [CommGroup G] [Field F] [CharZero F]
    (S : G → F → Prop)
    (mul : ∀ x y a b, S x a → S y b → S (x * y) (a + b))
    (cover : ∀ x, ∃ n : ℕ, 0 < n ∧ ∃ a, S (x ^ n) a)
    (single : ∀ x a b, S x a → S x b → a = b) :
    ∃! f : G →* Multiplicative F, ∀ x y, S x y → f x = Multiplicative.ofAdd y := by
  have powers (x : G) (a : F) (h : S x a) (n : ℕ) (hn : 0 < n) :
      S (x ^ n) ((n : F) * a) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hz : n = 0
      · subst n
        simpa using h
      · rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
        exact mul _ _ _ _ (ih (Nat.pos_of_ne_zero hz)) h
  choose n hn exists_a using cover
  choose a ha using exists_a
  let b (x : G) := a x / (n x : F)
  have calc_power (x : G) (m : ℕ) (hm : 0 < m) (z : F) (hz : S (x ^ m) z) :
      (m : F) * b x = z := by
    have h₁ := powers _ _ (ha x) m hm
    have h₂ := powers _ _ hz (n x) (hn x)
    rw [← pow_mul, Nat.mul_comm, pow_mul] at h₁
    have he := single _ _ _ h₁ h₂
    unfold b
    rw [← mul_div_assoc, he, mul_comm (n x : F), mul_div_cancel_right₀]
    exact Nat.cast_ne_zero.mpr (hn x).ne'
  have add (x y : G) : b (x * y) = b x + b y := by
    have hx := powers _ _ (ha x) (n y) (hn y)
    have hy := powers _ _ (ha y) (n x) (hn x)
    rw [← pow_mul] at hx
    rw [← pow_mul, Nat.mul_comm] at hy
    have hxy := mul _ _ _ _ hx hy
    rw [← mul_pow] at hxy
    have hp := Nat.mul_pos (hn x) (hn y)
    apply mul_left_cancel₀ (show ((n x * n y : ℕ) : F) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne')
    rw [mul_add, calc_power _ _ hp _ hxy, calc_power _ _ hp _ hx, calc_power _ _ hp _ hy]
  let f : G →* Multiplicative F :=
    { toFun := fun x => Multiplicative.ofAdd (b x)
      map_one' := by
        have h := add 1 1
        rw [one_mul] at h
        exact congrArg Multiplicative.ofAdd (show b 1 = 0 by
          exact add_left_cancel (show b 1 + b 1 = b 1 + 0 by rw [← h, add_zero]))
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (add x y) }
  have extends_f (x : G) (z : F) (h : S x z) : f x = Multiplicative.ofAdd z := by
    change Multiplicative.ofAdd (b x) = Multiplicative.ofAdd z
    apply congrArg Multiplicative.ofAdd
    simpa using calc_power x 1 (by decide) z (by simpa using h)
  refine ⟨f, extends_f, ?_⟩
  intro g hg
  apply MonoidHom.ext
  intro x
  have he := (hg _ _ (ha x)).trans (extends_f _ _ (ha x)).symm
  rw [map_pow, map_pow] at he
  apply Multiplicative.toAdd.injective
  have ht := congrArg Multiplicative.toAdd he
  change n x • (g x).toAdd = n x • (f x).toAdd at ht
  rw [nsmul_eq_mul, nsmul_eq_mul] at ht
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (hn x).ne') ht

end Q484.Mixed

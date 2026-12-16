import Mathlib

namespace Q484.Height

variable {G K : Type*} [AddCommGroup G] [Field K] [CharZero K]

-- Lines 2345–2350. Only four generic instances are needed.
theorem quadratic_all [Module.IsTorsionFree ℤ G] (h : G → K) (h0 : h 0 = 0)
    (he : ∀ x, h (-x) = h x)
    (hg : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
      h (x+y) + h (x-y) = 2*h x + 2*h y) :
    ∀ x y, h (x+y) + h (x-y) = 2*h x + 2*h y := by
  have dbl (x : G) (hx : x ≠ 0) : h (x+x) = 4*h x := by
    have inj : Function.Injective (fun n : ℤ => n • x) := by
      intro m n eq
      have hz : (m-n) • x = 0 := by rw [sub_smul, show m • x = n • x from eq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hx)
    have step (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) (hd : m ≠ n) (hs : m ≠ -n) :
        h ((m+n) • x) + h ((m-n) • x) = 2*h (m • x) + 2*h (n • x) := by
      rw [add_smul, sub_smul]
      apply hg
      · simpa using inj.ne hm
      · simpa using inj.ne hn
      · exact inj.ne hd
      · simpa using inj.ne hs
    have a := step 2 1 (by decide) (by decide) (by decide) (by decide)
    have b := step 3 1 (by decide) (by decide) (by decide) (by decide)
    have c := step 4 1 (by decide) (by decide) (by decide) (by decide)
    have d := step 3 2 (by decide) (by decide) (by decide) (by decide)
    simp only [show (2:ℤ)+1 = 3 by decide, show (2:ℤ)-1 = 1 by decide,
      show (3:ℤ)+1 = 4 by decide, show (3:ℤ)-1 = 2 by decide,
      show (4:ℤ)+1 = 5 by decide, show (4:ℤ)-1 = 3 by decide,
      show (3:ℤ)+2 = 5 by decide, show (3:ℤ)-2 = 1 by decide, one_smul] at a b c d
    rw [show x+x = (2:ℤ) • x by abel]
    apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
    linear_combination c - d + 2*b + a
  intro x y
  by_cases hx : x = 0
  · rw [hx, zero_add, zero_sub, he, h0]
    ring
  by_cases hy : y = 0
  · rw [hy, add_zero, sub_zero, h0]
    ring
  by_cases hd : x = y
  · subst y
    rw [dbl x hx, sub_self, h0]
    ring
  by_cases hs : x = -y
  · subst x
    rw [neg_add_cancel, h0, sub_eq_add_neg, dbl (-y) hx, he]
    ring
  exact hg x y hx hy hd hs

def heightPolar (h : G → K) (x y : G) : K := (h (x+y) - h x - h y) / 2

theorem heightPolar_bilinear (h : G → K) (h0 : h 0 = 0)
    (hp : ∀ x y, h (x+y) + h (x-y) = 2*h x + 2*h y) :
    (∀ x y, heightPolar h x y = heightPolar h y x) ∧
    (∀ x y z, heightPolar h (x+y) z = heightPolar h x z + heightPolar h y z) ∧
    (∀ x y z, heightPolar h x (y+z) = heightPolar h x y + heightPolar h x z) ∧
    (∀ x, heightPolar h x x = h x) := by
  have symm (x y : G) : heightPolar h x y = heightPolar h y x := by
    unfold heightPolar
    rw [add_comm x y]
    ring
  have shift (x y z : G) :
      heightPolar h (x+y) z + heightPolar h (x-y) z = 2*heightPolar h x z := by
    unfold heightPolar
    rw [show x+y+z = x+z+y by abel, show x-y+z = x+z-y by abel]
    rw [← add_div, ← mul_div_assoc]
    apply congrArg (fun t : K => t / 2)
    linear_combination hp (x+z) y - hp x y
  have odd (x z : G) : heightPolar h (-x) z = -heightPolar h x z := by
    have s := shift 0 x z
    have hz : heightPolar h 0 z = 0 := by simp [heightPolar, h0]
    rw [zero_add, zero_sub, hz, mul_zero] at s
    linear_combination s
  have left (x y z : G) :
      heightPolar h (x+y) z = heightPolar h x z + heightPolar h y z := by
    have s := shift y x z
    rw [add_comm y x, ← neg_sub x y, odd] at s
    apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
    linear_combination shift x y z + s
  refine ⟨symm, left, ?_, ?_⟩
  · intro x y z
    rw [symm x (y+z), left, symm y x, symm z x]
  · intro x
    have s := hp x x
    rw [sub_self, h0] at s
    unfold heightPolar
    apply (div_eq_iff (by norm_num : (2 : K) ≠ 0)).mpr
    linear_combination s

end Q484.Height

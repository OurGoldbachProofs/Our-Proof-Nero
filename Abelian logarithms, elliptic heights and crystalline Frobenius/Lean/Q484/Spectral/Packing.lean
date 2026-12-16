import Mathlib

namespace Q484.Spectral

/-! Integer packing in Q484_Heights_Frobenius.tex, lines 4865–4876. -/

def packingBound (A r s : ℕ) : ℕ :=
  (A + (r - 1)) / r + s * (r - 1)

theorem packing_capacity (A r s : ℕ) (hr : 0 < r) :
    A + r * (s * (r - 1)) ≤ r * packingBound A r s ∧
    r * packingBound A r s ≤ A + (r - 1) + r * (s * (r - 1)) := by
  have h := Nat.mod_add_div (A + (r - 1)) r
  have hm := Nat.mod_lt (A + (r - 1)) hr
  unfold packingBound
  rw [Nat.mul_add]
  omega

theorem packing_y_lt {A r s j a b : ℕ} (hj : j ≤ s) (ha : a < r)
    (hb : b < (A + (r - 1)) / r) :
    b + j * a < packingBound A r s :=
  Nat.add_lt_add_of_lt_of_le hb (Nat.mul_le_mul hj (by omega))

theorem packing_quotient_lt {A r i : ℕ} (hr : 0 < r) (hi : i < A) :
    i / r < (A + (r - 1)) / r := by
  have h := (packing_capacity A r 0 hr).1
  simp only [packingBound, zero_mul, add_zero, mul_zero] at h
  rw [Nat.div_lt_iff_lt_mul hr, Nat.mul_comm]
  exact hi.trans_le h

/-- At time j the coordinates are a = i % r and y = i / r + j * a. -/
def packingEmbedding (A r s j : ℕ) (hr : 0 < r) (hj : j ≤ s) :
    Fin A ↪ Fin r × Fin (packingBound A r s) where
  toFun i :=
    (⟨i.val % r, Nat.mod_lt _ hr⟩,
     ⟨i.val / r + j * (i.val % r),
       packing_y_lt hj (Nat.mod_lt _ hr) (packing_quotient_lt hr i.isLt)⟩)
  inj' := by
    intro i k h
    have ha : i.val % r = k.val % r := congrArg (fun x => x.1.val) h
    have hy : i.val / r + j * (i.val % r) = k.val / r + j * (k.val % r) :=
      congrArg (fun x => x.2.val) h
    rw [ha] at hy
    have hb := Nat.add_right_cancel hy
    apply Fin.ext
    calc
      i.val = i.val % r + r * (i.val / r) := (Nat.mod_add_div _ _).symm
      _ = k.val % r + r * (k.val / r) := by rw [ha, hb]
      _ = k.val := Nat.mod_add_div _ _

/-- Here T represents the integer scale U^300. -/
theorem packing_bound_sqrt (A T s : ℕ) (hT : 0 < T) (hs : s ≤ T) :
    packingBound A (max 1 (Nat.sqrt A / T)) s ≤ 3 * T * (Nat.sqrt A + 1) := by
  let r := max 1 (Nat.sqrt A / T)
  have hr : 0 < r := by
    unfold r
    omega
  have hd : Nat.sqrt A / T ≤ r := le_max_right _ _
  have hx : Nat.sqrt A < (r + 1) * T :=
    (Nat.div_lt_iff_lt_mul hT).mp (by omega)
  have hsize : Nat.sqrt A + 1 ≤ 2 * r * T :=
    (show Nat.sqrt A + 1 ≤ (r + 1) * T by omega).trans
      (Nat.mul_le_mul_right T (by omega))
  have hA : A ≤ (2 * T * (Nat.sqrt A + 1)) * r := by
    calc
      A ≤ (Nat.sqrt A + 1) * (Nat.sqrt A + 1) := (Nat.lt_succ_sqrt A).le
      _ ≤ (2 * r * T) * (Nat.sqrt A + 1) := Nat.mul_le_mul_right _ hsize
      _ = _ := by ring
  have hc : (A + (r - 1)) / r < 2 * T * (Nat.sqrt A + 1) + 1 := by
    rw [Nat.div_lt_iff_lt_mul hr, Nat.add_mul, one_mul]
    omega
  have hr' : r - 1 ≤ Nat.sqrt A + 1 := by
    have := Nat.div_le_self (Nat.sqrt A) T
    unfold r
    omega
  change (A + (r - 1)) / r + s * (r - 1) ≤ _
  calc
    _ ≤ 2 * T * (Nat.sqrt A + 1) + T * (Nat.sqrt A + 1) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul hs hr')
    _ = _ := by ring

/-- The relative excess is at most (s+1)/T² whenever A is positive. -/
theorem packing_excess (A T s : ℕ) :
    let r := max 1 (Nat.sqrt A / T)
    (r * packingBound A r s - A) * T ^ 2 ≤ (s + 1) * A := by
  intro r
  by_cases h : Nat.sqrt A / T ≤ 1
  · have hr : r = 1 := max_eq_left h
    simp [hr, packingBound]
  have hr : r = Nat.sqrt A / T := max_eq_right (by omega)
  have hr0 : 0 < r := by omega
  have ht : r * T ≤ Nat.sqrt A := by
    rw [hr]
    exact Nat.div_mul_le_self _ _
  have hsq : r * T * (r * T) ≤ A :=
    (Nat.mul_le_mul ht ht).trans (Nat.sqrt_le A)
  have hex : r * packingBound A r s - A ≤ (r - 1) + r * (s * (r - 1)) := by
    have := (packing_capacity A r s hr0).2
    omega
  calc
    _ ≤ (r * r + r * (s * r)) * T ^ 2 := by
      apply Nat.mul_le_mul_right
      apply hex.trans
      exact Nat.add_le_add
        ((Nat.sub_le r 1).trans (by simpa using Nat.mul_le_mul_left r hr0))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le r 1)))
    _ = (s + 1) * (r * T * (r * T)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsq

end Q484.Spectral

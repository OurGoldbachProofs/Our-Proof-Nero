import Mathlib

namespace Q473Plus.Surface

variable {I : Type*} {p n t s : ℕ} [Fact p.Prime] {w : I → ℤ}
    {X Y : Matrix I I ℤ_[p]}

private theorem weighted_witness (n t : ℕ) (a b : ℤ) :
    ∃ k : ℕ, (t : ℤ) ≤ (max n 1 : ℕ) * (k : ℤ) + b - a := by
  refine ⟨((t : ℤ)+a-b).toNat,?_⟩
  have h : (1 : ℤ) ≤ (max n 1 : ℕ) := by omega
  have l := mul_le_mul_of_nonneg_right h
    (Int.ofNat_nonneg ((t : ℤ)+a-b).toNat)
  rw [one_mul] at l
  omega

def weightedError (p n : ℕ) [Fact p.Prime] (w : I → ℤ) (t : ℕ) :
    Submodule ℤ_[p] (Matrix I I ℤ_[p]) where
  carrier := {X | ∀ i j, ∃ k : ℕ, (t : ℤ) ≤ (max n 1 : ℕ) * (k : ℤ) + w j - w i ∧
    (p : ℤ_[p])^k ∣ X i j}
  zero_mem' := by
    intro i j
    obtain ⟨k,h⟩ := weighted_witness n t (w i) (w j)
    exact ⟨k,h,dvd_zero _⟩
  add_mem' := by
    intro X Y hx hy i j
    obtain ⟨a,ha,da⟩ := hx i j
    obtain ⟨b,hb,db⟩ := hy i j
    rcases le_total a b with h|h
    · exact ⟨a,ha,dvd_add da ((pow_dvd_pow _ h).trans db)⟩
    · exact ⟨b,hb,dvd_add ((pow_dvd_pow _ h).trans da) db⟩
  smul_mem' := by
    intro c X hx i j
    obtain ⟨a,ha,da⟩ := hx i j
    exact ⟨a,ha,dvd_mul_of_dvd_right da c⟩

theorem weightedError_mem (hn : 0 < n) :
    X ∈ weightedError p n w t ↔ ∀ i j, ∃ k : ℕ,
      (t : ℤ) ≤ (n : ℤ) * k + w j - w i ∧ (p : ℤ_[p])^k ∣ X i j := by
  change (∀ i j, ∃ k : ℕ, (t : ℤ) ≤ (max n 1 : ℕ) * (k : ℤ) + w j - w i ∧
    (p : ℤ_[p])^k ∣ X i j) ↔ _
  rw [max_eq_left hn]

theorem weightedError_anti (h : s ≤ t) : weightedError p n w t ≤ weightedError p n w s := by
  intro X hx i j
  obtain ⟨k,hk,d⟩ := hx i j
  exact ⟨k,(Int.ofNat_le.mpr h).trans hk,d⟩

theorem weightedError_mul [Fintype I] (hX : X ∈ weightedError p n w t)
    (hY : Y ∈ weightedError p n w s) : X*Y ∈ weightedError p n w (t+s) := by
  classical
  let f := fun k : I => Matrix.of (fun i j => X i k * Y k j)
  have eq : X*Y = ∑ k, f k := by
    ext i j
    simp [Matrix.mul_apply,Matrix.sum_apply,f]
  rw [eq]
  apply Submodule.sum_mem
  intro k _ i j
  obtain ⟨a,ha,da⟩ := hX i k
  obtain ⟨b,hb,db⟩ := hY k j
  refine ⟨a+b,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_add,mul_add]
    omega
  · rw [pow_add]
    exact mul_dvd_mul da db

theorem weightedError_depth (hn : 0 < n) (hw : ∀ i, -(n : ℤ) ≤ w i ∧ w i ≤ n)
    {k : ℕ} (ht : n*k+2*n ≤ t) (hX : X ∈ weightedError p n w t) (i j : I) :
    (p : ℤ_[p])^k ∣ X i j := by
  obtain ⟨a,ha,da⟩ := (weightedError_mem hn).mp hX i j
  refine (pow_dvd_pow _ ?_).trans da
  by_contra! h
  have h' := Nat.mul_lt_mul_of_pos_left h hn
  have hi := hw i
  have hj := hw j
  have e : (n : ℤ)*a = ((n*a : ℕ) : ℤ) := by simp
  rw [e] at ha
  omega

end Q473Plus.Surface


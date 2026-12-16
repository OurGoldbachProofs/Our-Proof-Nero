import Mathlib

namespace Q484.Crystal
variable {R : Type*} [CommRing R]

def SliceLinear (I : Ideal R) (P : (Fin 5 → R) → R)
    (dP : (Fin 5 → R) →ₗ[R] R) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x v : Fin 5 → R, (∀ i, x i ∈ I) → (∀ i, v i ∈ I^n) →
    P (x + v) - P x - dP v ∈ I^(n+1)

namespace SliceLinear
variable {I : Ideal R} {P Q : (Fin 5 → R) → R}
    {dP dQ : (Fin 5 → R) →ₗ[R] R}

theorem const (I : Ideal R) (c : R) : SliceLinear I (fun _ => c) 0 := by
  intro n hn x v hx hv
  simp

theorem coord (I : Ideal R) (i : Fin 5) :
    SliceLinear I (fun x => x i) (LinearMap.proj i) := by
  intro n hn x v hx hv
  simp

theorem add (h : SliceLinear I P dP) (g : SliceLinear I Q dQ) :
    SliceLinear I (fun x => P x + Q x) (dP + dQ) := by
  intro n hn x v hx hv
  rw [LinearMap.add_apply]
  convert (I^(n+1)).add_mem (h n hn x v hx hv) (g n hn x v hx hv) using 1
  ring

theorem sub (h : SliceLinear I P dP) (g : SliceLinear I Q dQ) :
    SliceLinear I (fun x => P x - Q x) (dP - dQ) := by
  intro n hn x v hx hv
  rw [LinearMap.sub_apply]
  convert (I^(n+1)).sub_mem (h n hn x v hx hv) (g n hn x v hx hv) using 1
  ring

theorem neg (h : SliceLinear I P dP) :
    SliceLinear I (fun x => -P x) (-dP) := by
  simpa using (const I 0).sub h

theorem linear_mem (J : Ideal R) (d : (Fin 5 → R) →ₗ[R] R)
    {v : Fin 5 → R} (hv : ∀ i, v i ∈ J) : d v ∈ J := by
  have e : (∑ i, v i • (Pi.single i 1 : Fin 5 → R)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← e, map_sum]
  apply J.sum_mem
  intro i _
  rw [map_smul, smul_eq_mul]
  exact J.mul_mem_right _ (hv i)

theorem at_zero (h : SliceLinear I P dP) {x : Fin 5 → R}
    (hx : ∀ i, x i ∈ I) : P x - P 0 ∈ I := by
  have e := h 1 le_rfl 0 x (by simp) (by simpa using hx)
  rw [zero_add] at e
  have low : I^(1+1) ≤ I := by simpa using
    (Ideal.pow_le_pow_right (I := I) (show 1 ≤ 1+1 by decide))
  simpa using I.add_mem (low e) (linear_mem I dP hx)

theorem mul (h : SliceLinear I P dP) (g : SliceLinear I Q dQ) :
    SliceLinear I (fun x => P x * Q x) (P 0 • dQ + Q 0 • dP) := by
  intro n hn x v hx hv
  have low : I^n ≤ I := by simpa using (Ideal.pow_le_pow_right (I := I) hn)
  have hp := h.at_zero (x := x + v) (fun i => I.add_mem (hx i) (low (hv i)))
  have hq := g.at_zero hx
  have left : dQ v * (P (x+v) - P 0) ∈ I^(n+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul (linear_mem _ dQ hv) hp
  have right : dP v * (Q x - Q 0) ∈ I^(n+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul (linear_mem _ dP hv) hq
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  convert (I^(n+1)).add_mem
    ((I^(n+1)).add_mem ((I^(n+1)).mul_mem_left (P (x+v)) (g n hn x v hx hv))
      ((I^(n+1)).mul_mem_left (Q x) (h n hn x v hx hv)))
    ((I^(n+1)).add_mem left right) using 1
  ring

theorem pow (h : SliceLinear I P dP) (k : ℕ) :
    SliceLinear I (fun x => P x ^ k) (((k : R) * P 0 ^ (k-1)) • dP) := by
  induction k with
  | zero => simpa using const I 1
  | succ k ih =>
    simp only [pow_succ, Nat.add_sub_cancel]
    have hm := ih.mul h
    rw [show P 0 ^ k • dP + P 0 • (((k : R) * P 0 ^ (k-1)) • dP) =
        (((↑(k+1 : ℕ) : R) * P 0 ^ k) • dP) by
          rw [smul_smul, ← add_smul]
          congr 1
          cases k with
          | zero => simp
          | succ k => simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring] at hm
    exact hm

end SliceLinear
end Q484.Crystal

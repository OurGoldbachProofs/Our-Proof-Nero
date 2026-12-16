import Q473Plus.Exact.RealizationDouble
import Q473Plus.Lie.Nested

namespace Q473Plus.Exact.Words

open Matrix Q473Plus.Lie
variable {n : ℕ} {R : Type*} [CommRing R]

theorem weight_layers (p : R) (r : ℕ) (hn : 3 ≤ n)
    (odd : Odd n) (cop : Nat.Coprime r n) (h : ℕ) :
    layer (matrixBracket R n) (weightSL p n r) h = weightSL p n (r*2^h) := by
  induction h with
  | zero => simp [layer]
  | succ h ih =>
    have cc : Nat.Coprime (r*2^h) n := by
      have ht : Nat.Coprime 2 n := by
        obtain ⟨k,hk⟩ := odd
        show Nat.gcd 2 n = 1
        rw [Nat.gcd_rec 2 n, show n % 2 = 1 by omega]
        decide
      exact cop.mul_left (ht.pow_left h)
    have hs : 0 < (r*2^h)%n := by
      by_contra! bad
      have eq : (r*2^h)%n = 0 := by omega
      have gcd : Nat.gcd (r*2^h) n = 1 := cc
      rw [Nat.gcd_comm, Nat.gcd_rec n _,eq,Nat.gcd_zero_left] at gcd
      omega
    rw [layer,ih,pow_succ,← mul_assoc,mul_two]
    exact weightSL_double p _ hn hs cc

theorem cost_margin (t : ℕ) (ht : 30*n ≤ t) (i j : Fin n) :
    12 + cost t i j ≤ cost (t+t) i j := by
  have h := (cost_le (t+t) i j _).mp le_rfl
  have hd : 12 ≤ cost (t+t) i j := by
    by_contra! bad
    have := Nat.mul_le_mul_right n (show cost (t+t) i j ≤ 11 by omega)
    omega
  have he : cost t i j ≤ cost (t+t) i j - 12 := by
    rw [cost_le,Nat.sub_mul]
    have := Nat.mul_le_mul_right n hd
    omega
  omega

theorem deep_weight [IsDomain R] (p : R) (hp : p ≠ 0)
    (t : ℕ) (ht : 30*n ≤ t) :
    weightSL p n (t+t) ≤ scaled p 12 (weightSL p n t) := by
  intro A hA
  have h (i j : Fin n) : p ^ 12 * p ^ cost t i j ∣ A i j := by
    rw [← pow_add]
    exact dvd_trans (pow_dvd_pow p (cost_margin t ht i j)) (hA.2 i j)
  choose B hB using h
  let C : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => p ^ cost t i j * B i j
  have eq : p ^ 12 • C = A := by
    ext i j
    change p ^ 12 * (p ^ cost t i j * B i j) = A i j
    rw [hB, mul_assoc]
  have hc : C.trace = 0 := by
    have e : (p ^ 12 • C).trace = 0 := by rw [eq]; exact hA.1
    rw [Matrix.trace_smul,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hp)
  exact ⟨C,⟨hc,fun i j => ⟨B i j,rfl⟩⟩,eq⟩

theorem weight_power [IsDomain R] (p : R) (hp : p ≠ 0)
    (t : ℕ) (ht : 30*n ≤ t) (X : Matrix (Fin n) (Fin n) R) (hx : X ∈ weightSL p n t)
    (Y : Matrix (Fin n) (Fin n) R) (hy : Y ∈ weightSL p n t) :
    matrixBracket R n X Y ∈ scaled p 12 (weightSL p n t) :=
  deep_weight p hp t ht (upper_bracket p n t (Submodule.subset_span ⟨X,hx,Y,hy,rfl⟩))

end Q473Plus.Exact.Words

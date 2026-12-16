import Mathlib
namespace Q473Plus.Lie.Nearby
open Matrix
variable {V I : Type} [CommRing V] [IsDomain V] [ValuationRing V]

theorem repeat_dvd (t x a b c d : V)
    (ha : t ∣ x - a*b) (hc : t ∣ x - c*d) (had : t ∣ a*d) (hcb : t ∣ c*b) :
    t ∣ x := by
  obtain ⟨z,hz | hz⟩ := PreValuationRing.cond a c
  · have hd : t ∣ c*d := by
      rw [← hz,mul_right_comm]
      exact dvd_mul_of_dvd_left had _
    simpa using dvd_add hc hd
  · have hb : t ∣ a*b := by
      rw [← hz,mul_right_comm]
      exact dvd_mul_of_dvd_left hcb _
    simpa using dvd_add ha hb

def Repeated (X : Matrix I I V) : Prop :=
  ∀ i j, X i j = 0 ∨ ∃ k l, X k l = X i j ∧ X i l = 0 ∧ X k j = 0

theorem repeated_dvd (t : V) (X : Matrix I I V) (rep : Repeated X)
    (w u : I → V) (approx : ∀ i j, t ∣ X i j - w i * u j) :
    ∀ i j, t ∣ X i j := by
  intro i j
  rcases rep i j with e | ⟨k,l,he,h₁,h₂⟩
  · rw [e]; exact dvd_zero _
  refine repeat_dvd t _ (w i) (u j) (w k) (u l) (approx i j) ?_ ?_ ?_
  · rw [← he]; exact approx k l
  · simpa [h₁] using approx i l
  · simpa [h₂] using approx k j

variable [Fintype I]
theorem matrix_dvd_mul_left (t : V) (P X : Matrix I I V) (h : ∀ i j, t ∣ X i j) :
    ∀ i j, t ∣ (P * X) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (h k j) _

theorem matrix_dvd_mul_right (t : V) (X Q : Matrix I I V) (h : ∀ i j, t ∣ X i j) :
    ∀ i j, t ∣ (X * Q) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (h i k) _

theorem repeated_transfer [DecidableEq I] (t δ : V) (P Q X : Matrix I I V)
    (inv : Q * P = δ • (1 : Matrix I I V)) (rep : Repeated (P * X * Q))
    (w u : I → V) (approx : ∀ i j, t ∣ X i j - w i * u j) :
    ∀ i j, t ∣ δ^2 * X i j := by
  have h : ∀ i j, t ∣ (P * X * Q) i j :=
    repeated_dvd t _ rep (P *ᵥ w) (u ᵥ* Q) (by
      have h₁ := matrix_dvd_mul_left t P (X - vecMulVec w u) approx
      have h₂ := matrix_dvd_mul_right t _ Q h₁
      rw [mul_sub,sub_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul] at h₂
      exact h₂)
  have h₃ := matrix_dvd_mul_right t _ P (matrix_dvd_mul_left t Q _ h)
  rw [← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,inv,Matrix.mul_assoc _ Q P,inv,
    smul_mul_assoc,one_mul,smul_mul_assoc,mul_smul_comm,mul_one,smul_smul,← pow_two] at h₃
  exact h₃
end Q473Plus.Lie.Nearby

import GapsSieveBase
open Finset Filter
namespace Gaps.Sieve

theorem single_scalar {B D α P Q S X Y U r ε : ℝ} {k : ℕ}
    (hD : 1 ≤ D) (hα : 0 < α) (hu : 0 ≤ U) (hp : 0 ≤ P)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hr : 0 ≤ r)
    (hM : U ≤ 3*α*D) (hB : α*D ≤ 1.001*B)
    (hP : 0.999*X ≤ P*B)
    (hε : 0 < ε) (he : ε*(3*α)^(k+1)*4 ≤ 0.02*r)
    (hY : (3*α)^2 * Y ≤ 0.02*r*X)
    (hk : 1 ≤ k) (hq : 2.8*r*B*D^(k+1) ≤ Q)
    (herr : |S-P*Q| ≤ U^2*(Y+P*(ε*U^k))) :
    2.7*r*X*D^(k+1) ≤ S := by
  have hd : 0 < D := by linarith
  have hb : 0 ≤ B := by nlinarith
  have p1 : U ≤ 4*B := by linarith
  have p2 : U^2 * Y ≤ 0.02*r*X*D^(k+1) := by
    calc
      _ ≤ (3*α*D)^2 * Y := by gcongr
      _ = (3*α)^2 * Y * D^2 := by ring
      _ ≤ _ := mul_le_mul hY (pow_le_pow_right₀ hD (show 2 ≤ k+1 by omega))
        (sq_nonneg _) (by positivity)
  have p3 : U^2 * (ε*U^k) ≤ 0.02*r*B*D^(k+1) := by
    calc
      _ = ε*U^(k+1)*U := by ring
      _ ≤ ε*(3*α*D)^(k+1)*(4*B) := by gcongr
      _ = ε*(3*α)^(k+1)*4 * B *D^(k+1) := by rw [mul_pow (3*α) D]; ring
      _ ≤ _ := by gcongr
  have h4 := mul_le_mul_of_nonneg_left hq hp
  have h5 := mul_le_mul_of_nonneg_left p3 hp
  have h6 := mul_le_mul_of_nonneg_right hP (show 0 ≤ r*D^(k+1) by positivity)
  linarith only [(abs_le.mp herr).1,p2,h4,h5,h6,show 0 ≤ r*X*D^(k+1) by positivity]

theorem single_scale {W N : ℕ} (hw : 0 < W) (hn : 1 < N)
    (h : 0.999*(N:ℝ)/Real.log N ≤ (Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N) :
    0.999*((N:ℝ)/W) ≤ ((Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N) /
      W.totient * varB W N := by
  have hp := Nat.totient_pos.mpr hw
  have hL := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  unfold varB
  have := (div_le_iff₀ hL).mp h
  field_simp
  linarith
#print axioms single_scalar
#print axioms single_scale
end Gaps.Sieve

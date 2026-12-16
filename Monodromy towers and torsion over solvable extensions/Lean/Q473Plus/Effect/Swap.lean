import Mathlib

namespace Q473Plus.Effect.Swap

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {R : Type*} [CommRing R]

def swapPoly (S : Matrix I I R) : ℕ → Matrix I I R
  | 0 => S
  | n + 1 => if n = 0 then S else
      swapPoly S n * ((((n + 1 : ℕ) : R) ^ 2) • (S * S) - 1)

theorem swapPoly_map {L : Type*} [CommRing L] (f : R →+* L)
    (S : Matrix I I R) (n : ℕ) :
    f.mapMatrix (swapPoly S n) = swapPoly (f.mapMatrix S) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [swapPoly, swapPoly]
    split
    · rfl
    · rw [map_mul, ih, map_sub, map_one]
      congr 2
      rw [← map_mul]
      ext i j
      change f (_ * (S * S) i j) = _ * f ((S * S) i j)
      rw [map_mul, map_pow, map_natCast]

theorem reduce_identity {K L : Type*} [CommRing K] [CommRing L]
    (embed : R →+* K) (inj : Function.Injective embed) (reduce : R →+* L)
    (S : Matrix I I R) (n : ℕ) (h : swapPoly (embed.mapMatrix S) n = 0) :
    swapPoly (reduce.mapMatrix S) n = 0 := by
  rw [← swapPoly_map] at h ⊢
  have hz : swapPoly S n = 0 := by
    ext i j
    apply inj
    rw [Matrix.zero_apply, map_zero]
    exact congrArg (fun A : Matrix I I K => A i j) h
  rw [hz, map_zero]

theorem fixed_zero_aux {K : Type*} [Field K] (S : Matrix I I K)
    (w : I → K) (hw : S.mulVec w = w) (n : ℕ)
    (hgood : ∀ m : ℕ, 2 ≤ m → m ≤ n → (m : K)^2 ≠ 1)
    (hz : (swapPoly S n).mulVec w = 0) : w = 0 := by
  induction n with
  | zero => exact hw.symm.trans hz
  | succ n ih =>
    rw [swapPoly] at hz
    split at hz
    · exact hw.symm.trans hz
    · apply ih (fun m h hm => hgood m h (by omega))
      rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, hw, hw, Matrix.one_mulVec,
        show (((n + 1 : ℕ) : K) ^ 2) • w - w =
          ((((n + 1 : ℕ) : K) ^ 2) - 1) • w by rw [sub_smul, one_smul],
        Matrix.mulVec_smul] at hz
      exact (smul_eq_zero.mp hz).resolve_left
        (sub_ne_zero.mpr (hgood (n+1) (by omega) le_rfl))

theorem fixed_zero {N K : Type*} [Fintype N] [DecidableEq N] [Field K]
    (S : Matrix (N × N) (N × N) K) (g : ℕ) (hS : swapPoly S (2*g) = 0)
    (hgood : ∀ m : ℕ, 2 ≤ m → m ≤ 2*g → (m : K)^2 ≠ 1)
    (w : N × N → K) (hw : S.mulVec w = w) : w = 0 := by
  exact fixed_zero_aux S w hw (2*g) hgood (by rw [hS, Matrix.zero_mulVec])

end Q473Plus.Effect.Swap

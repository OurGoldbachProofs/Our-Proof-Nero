import Q473Plus.Effect.Localize
import Q473Plus.Lie.TraceOrder
import Q473Plus.Lie.TraceSplit

namespace Q473Plus.Effect.Swap
open Q473Plus.Lie.Primes

theorem traceModel_of_integral_order
    {N J K L σ : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    [Field K] [CharZero K] [Field L] [Fintype σ]
    {p D r : ℕ} [CharP L p]
    (A : σ → Matrix N N ℤ) (g : ℕ)
    (e : Fin r → Matrix N N ℤ) (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : M.det ≠ 0) (hd : M.det.natAbs ≤ D) (hp : D < p)
    (P : Matrix (J × J) (N × N) K) (Q : Matrix (N × N) (J × J) K)
    (inv : Q * P = 1) (C : Coordinates J)
    (change : P * integralTensor e (((Int.castRingHom K).mapMatrix M)⁻¹) = splitSwap C * P)
    (mult : ∀ x, 2 ≤ C.mult (C.block x) ∧ C.mult (C.block x) ≤ 2*g)
    (hunit : ∃ c : Fin r → ℤ, (1 : Matrix N N ℤ) = ∑ t, c t • e t)
    (hmul : ∀ i j, ∃ c : Fin r → ℤ, e i * e j = ∑ t, c t • e t)
    (hsub : ∀ s, ∃ c : Fin r → ℤ, A s = ∑ t, c t • e t)
    (hg : ∀ i j, M i j = (e i * e j).trace) :
    TraceModel A g L := by
  obtain ⟨embed, reduce, B, inj, hB⟩ :=
    gram_localize (K := K) (L := L) M hM (hd.trans_lt hp)
  obtain ⟨E, he, hspan, hmem⟩ := reduced_order L e A hunit hmul hsub
  refine traceModel_of_split_gram A g embed inj reduce e M hM hd hp B hB P Q inv C
    ?_ ?_ E he hspan hg hmem
  · have hu : IsUnit ((Int.castRingHom K).mapMatrix M).det := by
      rw [← RingHom.map_det, isUnit_iff_ne_zero]
      change (M.det : K) ≠ 0
      exact_mod_cast hM
    have hmap : embed.mapMatrix ((Int.castRingHom (Localization.Away M.det)).mapMatrix M) =
        (Int.castRingHom K).mapMatrix M := by
      ext i j
      change embed (M i j : Localization.Away M.det) = (M i j : K)
      rw [map_intCast]
    have hb : embed.mapMatrix B = ((Int.castRingHom K).mapMatrix M)⁻¹ := by
      have hh := congrArg embed.mapMatrix hB
      rw [map_mul, hmap, map_one] at hh
      calc
        _ = embed.mapMatrix B * (((Int.castRingHom K).mapMatrix M) *
            ((Int.castRingHom K).mapMatrix M)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, hh, Matrix.one_mul]
    have ht : embed.mapMatrix (integralTensor e B) = integralTensor e (embed.mapMatrix B) := by
      ext ⟨i,j⟩ ⟨a,b⟩
      change embed (∑ t, (e t i a : Localization.Away M.det) *
        (∑ k, B t k * (e k j b : Localization.Away M.det))) = _
      simp only [map_sum, map_mul, map_intCast]
      rfl
    rw [ht, hb]
    exact change
  · intro x
    obtain ⟨h1,h2⟩ := mult x
    exact ⟨h1, h2, Nat.cast_ne_zero.mpr (by omega)⟩

end Q473Plus.Effect.Swap

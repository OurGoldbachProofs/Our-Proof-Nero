import Q473Plus.Lie.TraceGram
import Q473Plus.Lie.TracePrime

namespace Q473Plus.Lie.Primes
open Q473.Rank Q473Plus.Effect.Swap

variable {N I K : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] [Field K]

theorem gram_det_unit {p D : ℕ} [CharP K p]
    (M : Matrix I I ℤ) (hM : M.det ≠ 0) (hd : M.det.natAbs ≤ D) (hp : D < p) :
    IsUnit ((Int.castRingHom K).mapMatrix M).det := by
  rw [← RingHom.map_det, isUnit_iff_ne_zero]
  change (M.det : K) ≠ 0
  have hn : (M.det.natAbs : K) ≠ 0 := by
    intro hz
    have hdiv := (CharP.cast_eq_zero_iff K p _).mp hz
    exact (not_le.mpr (hd.trans_lt hp)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hM) hdiv)
  intro hz
  apply hn
  rw [← Int.cast_natCast]
  rcases le_total 0 M.det with h | h
  · rw [Int.natAbs_of_nonneg h, hz]
  · rw [← Int.natAbs_neg M.det, Int.natAbs_of_nonneg (neg_nonneg.mpr h), Int.cast_neg, hz, neg_zero]

theorem traceModel_of_integral_gram
    {σ : Type} [Fintype σ] (A : σ → Matrix N N ℤ) (g : ℕ)
    {p D r : ℕ} [CharP K p]
    (E : Subalgebra K (Matrix N N K)) (e : Fin r → Matrix N N K)
    (he : ∀ t, e t ∈ E)
    (hspan : ∀ a ∈ E, ∃ c : Fin r → K, a = ∑ t, c t • e t)
    (M : Matrix (Fin r) (Fin r) ℤ) (hM : M.det ≠ 0)
    (hd : M.det.natAbs ≤ D) (hp : D < p)
    (hg : ∀ i j, (M i j : K) = (e i * e j).trace)
    (S : Matrix (N × N) (N × N) K)
    (hS : ∀ i j a b, S (i,j) (a,b) = ∑ t, e t i a *
      (∑ k, (((Int.castRingHom K).mapMatrix M)⁻¹ t k) • e k) j b)
    (hpoly : swapPoly S (2*g) = 0)
    (hmem : ∀ y : σ → K, linComb A y ∈ E) :
    TraceModel A g K := by
  have hu := gram_det_unit (K := K) M hM hd hp
  let G := (Int.castRingHom K).mapMatrix M
  exact ⟨E, r, e, _, S, traceBases_of_inverse E e he hspan G G⁻¹ hg
    (Matrix.nonsing_inv_mul G hu) (Matrix.mul_nonsing_inv G hu), hS, hpoly, hmem⟩

end Q473Plus.Lie.Primes

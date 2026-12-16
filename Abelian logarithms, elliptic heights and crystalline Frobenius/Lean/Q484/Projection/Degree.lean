import Mathlib

open MvPolynomial

namespace Q484.Projection
noncomputable section

set_option maxHeartbeats 800000

variable (k : Type*) [Field k] {σ : Type*} [DecidableEq σ]

def chartVar (j i : σ) : FractionRing (MvPolynomial σ k) :=
  (if i = j then 1 else algebraMap (MvPolynomial σ k) _ (X i)) /
    algebraMap (MvPolynomial σ k) _ (X j)

variable {k}

/-- Clearing one denominator at each multiplication by a variable preserves
the degree budget. The last identity records the inverse substitution. -/
theorem chartClear (j : σ) (f : MvPolynomial σ k) :
    ∃ (n : ℕ) (p : MvPolynomial σ k), p.totalDegree ≤ n ∧
      algebraMap _ (FractionRing (MvPolynomial σ k)) p =
        algebraMap (MvPolynomial σ k) _ (X j) ^ n * aeval (chartVar k j) f ∧
      algebraMap (MvPolynomial σ k) _ (X j) ^ n * aeval (chartVar k j) p =
        algebraMap _ (FractionRing (MvPolynomial σ k)) f := by
  let e := algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
  let x := e (X j)
  let T := aeval (R := k) (chartVar k j)
  have hx : x ≠ 0 := (map_ne_zero_iff e (IsFractionRing.injective _ _)).mpr (X_ne_zero j)
  have ht : T (X j) = x⁻¹ := by simp [T, chartVar, x, e]
  change ∃ (n : ℕ) (p : MvPolynomial σ k), p.totalDegree ≤ n ∧
    e p = x ^ n * T f ∧ x ^ n * T p = e f
  induction f using MvPolynomial.induction_on with
  | C a =>
    have he : T (C a) = e (C a) := by
      rw [show T (C a) = algebraMap k _ a from aeval_C _ _,
        IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) a]
      rfl
    exact ⟨0, C a, (totalDegree_C _).le, by rw [he, pow_zero, one_mul],
      by rw [he, pow_zero, one_mul]⟩
  | add f g hf hg =>
    obtain ⟨n, p, hp, hp₁, hp₂⟩ := hf
    obtain ⟨m, q, hq, hq₁, hq₂⟩ := hg
    refine ⟨n + m, X j ^ m * p + X j ^ n * q, ?_, ?_, ?_⟩
    · apply (totalDegree_add _ _).trans
      apply max_le
      · apply (totalDegree_mul _ _).trans
        rw [totalDegree_X_pow]
        omega
      · apply (totalDegree_mul _ _).trans
        rw [totalDegree_X_pow]
        omega
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, hp₁, hq₁, map_add, pow_add]
      change x ^ m * (x ^ n * T f) + x ^ n * (x ^ m * T g) = _
      ring
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, ht, map_add, ← hp₂, ← hq₂,
        pow_add, inv_pow, inv_pow]
      field_simp
  | mul_X f i hf =>
    obtain ⟨n, p, hp, hp₁, hp₂⟩ := hf
    let b : MvPolynomial σ k := if i = j then 1 else X i
    have hb : b.totalDegree ≤ 1 := by
      unfold b
      split <;> simp
    have h₁ : x * T (X i) = e b := by
      have hi : T (X i) = e b / x := by
        by_cases hij : i = j <;> simp [T, chartVar, b, x, e, hij]
      rw [hi, mul_div_cancel₀ _ hx]
    have h₂ : x * T b = e (X i) := by
      by_cases hij : i = j
      · simp [b, hij, x]
      · simpa [b, hij] using h₁
    refine ⟨n + 1, p * b, (totalDegree_mul _ _).trans (Nat.add_le_add hp hb), ?_, ?_⟩
    · rw [map_mul, hp₁, ← h₁, pow_succ, map_mul]
      ring
    · rw [pow_succ, map_mul, map_mul, ← hp₂, ← h₂]
      ring

theorem chart_aeval_injective (j : σ) :
    Function.Injective (aeval (R := k) (chartVar k j)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨n, p, _, hp, hq⟩ := chartClear j f
  rw [hf, mul_zero] at hp
  have hp' : p = 0 := (IsFractionRing.injective _ (FractionRing (MvPolynomial σ k)))
    (hp.trans (map_zero _).symm)
  rw [hp', map_zero, mul_zero] at hq
  exact (IsFractionRing.injective _ (FractionRing (MvPolynomial σ k)))
    (hq.symm.trans (map_zero _).symm)

theorem totalDegree_le_of_chart (j : σ) (f g : MvPolynomial σ k) (D : ℕ)
    (h : algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X j) ^ D *
      aeval (chartVar k j) f = algebraMap _ _ g) : f.totalDegree ≤ D := by
  by_cases hf : f = 0
  · simp [hf]
  let e := algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
  let x := e (X j)
  let T := aeval (R := k) (chartVar k j)
  have hx : x ≠ 0 := (map_ne_zero_iff e (IsFractionRing.injective _ _)).mpr (X_ne_zero j)
  have ht : T (X j) = x⁻¹ := by simp [T, chartVar, x, e]
  obtain ⟨n, p, hp, hp₁, hp₂⟩ := chartClear j g
  have he : X j ^ n * f = X j ^ D * p := by
    apply chart_aeval_injective (k := k) j
    change T _ = T _
    change x ^ D * T f = e g at h
    change x ^ n * T p = e g at hp₂
    rw [map_mul, map_mul, map_pow, map_pow, ht, inv_pow, inv_pow]
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_eq_div_iff (pow_ne_zero n hx)
      (pow_ne_zero D hx), mul_comm (T f), mul_comm (T p)]
    exact h.trans hp₂.symm
  have hd := totalDegree_mul (X j ^ D : MvPolynomial σ k) p
  rw [← he, totalDegree_mul_of_isDomain (pow_ne_zero n (X_ne_zero j)) hf,
    totalDegree_X_pow, totalDegree_X_pow] at hd
  omega

end
end Q484.Projection

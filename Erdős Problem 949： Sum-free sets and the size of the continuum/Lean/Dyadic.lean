import Geometry

namespace E949
open Finset
variable {ι : Type} {U : Set (ι → ℚ)} {p : ι → ℚ}

/-- Repeated leaves are allowed, and the input mass labels travel with them. -/
theorem Mix.average (n : ℕ) (x : ℕ → ι → ℚ) (a : ℕ → ℚ)
    (h : ∀ k < 2 ^ n, Mix p U (x k) (a k)) :
    Mix p U (fun i => (∑ k ∈ range (2 ^ n), x k i) / (2 : ℚ) ^ n)
      ((∑ k ∈ range (2 ^ n), a k) / (2 : ℚ) ^ n) := by
  induction n generalizing x a with
  | zero => simpa using h 0 (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_two] at h
    have left := ih x a (fun k hk => h k (by omega))
    have right := ih (fun k => x (2 ^ n + k)) (fun k => a (2 ^ n + k))
      (fun k hk => h _ (by omega))
    convert Mix.pair left right using 1
    · funext i
      simp only [mid, pow_succ, Nat.mul_two, sum_range_add]
      ring
    · simp only [pow_succ, Nat.mul_two, sum_range_add]
      ring

/-- Equal-weight representation of a dyadic convex combination. -/
theorem mix_of_range (n : ℕ) (x : ℕ → ι → ℚ)
    (h : ∀ k < 2 ^ n, x k ∈ insert p U) :
    ∃ a, Mix p U (fun i => (∑ k ∈ range (2 ^ n), x k i) / (2 : ℚ) ^ n) a := by
  classical
  refine ⟨_, Mix.average n x (fun k => if x k = p then 1 else 0) ?_⟩
  intro k hk
  by_cases he : x k = p
  · simpa [he] using (Mix.point : Mix p U p 1)
  · rw [if_neg he]
    exact Mix.offset ((Set.mem_insert_iff.mp (h k hk)).resolve_left he)

/-- A common dyadic denominator gives a finite family of repeated leaves. -/
theorem mix_of_weights {J : Type} [Fintype J] (n : ℕ) (w : J → ℕ)
    (hw : ∑ j, w j = 2 ^ n) (x : J → ι → ℚ)
    (hx : ∀ j, x j ∈ insert p U) :
    ∃ a, Mix p U (fun i => ∑ j, ((w j : ℚ) / 2 ^ n) * x j i) a := by
  classical
  let e : (Σ j, Fin (w j)) ≃ Fin (2 ^ n) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hw])
  let y : ℕ → ι → ℚ := fun k =>
    if hk : k < 2 ^ n then x (e.symm ⟨k, hk⟩).1 else p
  obtain ⟨a, ha⟩ := mix_of_range (p := p) (U := U) n y (by
    intro k hk
    simp only [y, dif_pos hk]
    exact hx _)
  refine ⟨a, ?_⟩
  convert ha using 1
  funext i
  have hs : (∑ k ∈ range (2 ^ n), y k i) = ∑ j, (w j : ℚ) * x j i := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => y k i)]
    rw [← Equiv.sum_comp e (fun k => y k.val i), Fintype.sum_sigma]
    simp [y]
  rw [hs, Finset.sum_div]
  exact Finset.sum_congr rfl (fun j _ => by ring)

#print axioms mix_of_weights
end E949

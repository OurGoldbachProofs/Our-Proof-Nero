import Q484.Local.ReceivingEval

open MvPolynomial Q484.Arch
namespace Q484.Local

theorem deletedEval {P F W I V : Type} [Field F] [DecidableEq I] {d J : ℕ}
    (K : P → Type) [∀ v, NormedField (K v)] [∀ v, Algebra F (K v)]
    (bad : W → Finset I) (jet : W → I → (Fin d → ℕ) → MvPolynomial V F)
    (b : ∀ v, W → I → (Fin d → ℕ) → K v) (x : ∀ v, V → K v) (prec m : ℝ)
    (ht : ∀ v u i, i ∉ bad u → ∀ k : Fin d → ℕ, (∑ l, k l) ≤ J →
      ‖b v u i k - eval (x v) (MvPolynomial.map (algebraMap F (K v)) (jet u i k))‖ ≤
        (2 : ℝ)^(-40 * prec))
    (ho : ∀ v u i, i ∉ bad u → ∀ k : Fin d → ℕ, (∑ l, k l) ≤ J →
      ‖b v u i k‖ ≤ (2 : ℝ)^m) :
    (∀ v u i (k : Fin d → ℕ), (∑ l, k l) ≤ J →
      ‖(if i ∈ bad u then 0 else b v u i k) -
        eval (x v) (MvPolynomial.map (algebraMap F (K v))
          (if i ∈ bad u then 0 else jet u i k))‖ ≤ (2 : ℝ)^(-40 * prec)) ∧
    (∀ v u i (k : Fin d → ℕ), (∑ l, k l) ≤ J →
      ‖(if i ∈ bad u then 0 else b v u i k)‖ ≤ (2 : ℝ)^m) := by
  constructor
  · intro v u i k hk
    by_cases hi : i ∈ bad u
    · rw [if_pos hi, if_pos hi, map_zero, map_zero, sub_zero, norm_zero]
      positivity
    · simpa only [if_neg hi] using ht v u i hi k hk
  · intro v u i k hk
    by_cases hi : i ∈ bad u
    · rw [if_pos hi, norm_zero]
      positivity
    · simpa only [if_neg hi] using ho v u i hi k hk

theorem deletedJetRank {K I Y : Type} [Field K] [DecidableEq I] [Fintype Y]
    {d : ℕ} (S : Finset (Fin d → ℕ)) (e : Y ≃ I × ↥S) (p : Equiv.Perm I)
    (bad : Finset I) (b : I → (Fin d → ℕ) → K) :
    (shiftedJet S e p b - shiftedJet S e p
      (fun i k => if i ∈ bad then 0 else b i k)).rank ≤ bad.card * S.card := by
  classical
  let C := (bad ×ˢ (Finset.univ (α := ↥S))).map e.symm.toEmbedding
  have hc : C.card = bad.card * S.card := by simp [C]
  rw [← hc]
  apply offBox_rank
  intro x hx y
  have hn : (e x).1 ∉ bad := by
    intro h
    apply hx
    exact Finset.mem_map.mpr ⟨e x, Finset.mem_product.mpr
      ⟨h, Finset.mem_univ _⟩, e.symm_apply_apply x⟩
  simp [shiftedJet, hn]

theorem deletedEvalRank {Y : Type} [Fintype Y] {P F W I V : Type} [Field F] [DecidableEq I] {d J : ℕ}
    (K : P → Type) [∀ v, NormedField (K v)] [∀ v, Algebra F (K v)]
    (S : Finset (Fin d → ℕ)) (e : P → Y ≃ I × ↥S) (p : Equiv.Perm I)
    (bad : W → Finset I) (jet : W → I → (Fin d → ℕ) → MvPolynomial V F)
    (b : ∀ v, W → I → (Fin d → ℕ) → K v) (x : ∀ v, V → K v) (prec m : ℝ)
    (ht : ∀ v u i, i ∉ bad u → ∀ k : Fin d → ℕ, (∑ l, k l) ≤ J →
      ‖b v u i k - eval (x v) (MvPolynomial.map (algebraMap F (K v)) (jet u i k))‖ ≤
        (2 : ℝ)^(-40 * prec))
    (ho : ∀ v u i, i ∉ bad u → ∀ k : Fin d → ℕ, (∑ l, k l) ≤ J →
      ‖b v u i k‖ ≤ (2 : ℝ)^m) :
    (∀ v u i (k : Fin d → ℕ), (∑ l, k l) ≤ J →
      ‖(if i ∈ bad u then 0 else b v u i k) -
        eval (x v) (MvPolynomial.map (algebraMap F (K v))
          (if i ∈ bad u then 0 else jet u i k))‖ ≤ (2 : ℝ)^(-40 * prec)) ∧
    (∀ v u i (k : Fin d → ℕ), (∑ l, k l) ≤ J →
      ‖(if i ∈ bad u then 0 else b v u i k)‖ ≤ (2 : ℝ)^m) ∧
    (∀ v u, (shiftedJet S (e v) p (b v u) - shiftedJet S (e v) p
      (fun i k => if i ∈ bad u then 0 else b v u i k)).rank ≤ (bad u).card * S.card) := by
  obtain ⟨h₁, h₂⟩ := deletedEval K bad jet b x prec m ht ho
  exact ⟨h₁, h₂, fun v u => deletedJetRank S (e v) p (bad u) (b v u)⟩

end Q484.Local


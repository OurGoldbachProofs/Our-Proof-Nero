import Q484.Tensor.Rank

namespace Q484.MovingCompare
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

def eraseRows (s : Finset I) (Z : Matrix I I K) : Matrix I I K :=
  Matrix.of fun i j => if i ∈ s then 0 else Z i j

theorem rank_rows (s : Finset I) (A : Matrix I I K)
    (h : ∀ i ∉ s, ∀ j, A i j = 0) : A.rank ≤ s.card := by
  let L : Matrix I (↥s) K := Matrix.of fun i k => if i = k.val then 1 else 0
  let R : Matrix (↥s) I K := Matrix.of fun k j => A k.val j
  have he : A = L * R := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single (⟨i,hi⟩ : ↥s)]
      · simp [L,R]
      · intro k _ hk
        have hn : i ≠ k.val := fun e => hk (Subtype.ext e.symm)
        simp [L,hn]
      · simp
    · rw [h i hi j]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have hn : i ≠ k.val := fun e => hi (e.symm ▸ k.property)
      simp [L,hn]
  rw [he]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

theorem row_split (s : Finset I) (Z : Matrix I I K) (τ : K →+* ℂ)
    {core error ε : Matrix I I ℂ} (hs : Z.map τ = core + error + ε) :
    ∃ L : Matrix I I ℂ, (eraseRows s Z).map τ = core + L + ε ∧
      L.rank ≤ error.rank + s.card := by
  refine ⟨error + ((eraseRows s Z).map τ - Z.map τ), ?_, ?_⟩
  · rw [hs]
    abel
  · refine (Tensor.rankSumBound _ _).trans (Nat.add_le_add_left ?_ _)
    apply rank_rows s
    intro i hi j
    simp [eraseRows,hi]

theorem row_split_all {Ω : Type} (s : Finset I) (Z : Matrix I I K)
    (τ : Ω → K →+* ℂ) {core error ε : Ω → Matrix I I ℂ}
    (hs : ∀ g, Z.map (τ g) = core g + error g + ε g) :
    ∃ L : Ω → Matrix I I ℂ, ∀ g,
      (eraseRows s Z).map (τ g) = core g + L g + ε g ∧
      (L g).rank ≤ (error g).rank + s.card := by
  exact Classical.axiomOfChoice (fun g => row_split s Z (τ g) (hs g))

end Q484.MovingCompare

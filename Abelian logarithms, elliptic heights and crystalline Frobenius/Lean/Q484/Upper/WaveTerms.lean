import Q484.Upper.FieldSlice

namespace Q484.Upper
open Q484.Compression
variable {K X S J : Type} [Field K] [Fintype X] [DecidableEq X]

theorem waveTerms (q : Finset J) (v : J → K) (l : J → S) :
    ∃ terms : List (K × List S),
      (∀ U : S → Matrix X X K, fieldStation U terms = ∑ j ∈ q, v j • U (l j)) ∧
      (∀ (σ : K →+* ℂ) (n : ℕ) (B : ℝ),
        stationCost n B (terms.map fun c => (σ c.1, c.2)) =
          ∑ j ∈ q, ‖σ (v j)‖ * ((n : ℝ) * 2 * B)) ∧
      terms.length = q.card ∧ ∀ c ∈ terms, c.2.length = 1 := by
  classical
  induction q using Finset.induction_on with
  | empty =>
    exact ⟨[], by simp [fieldStation, stationCost]⟩
  | @insert j q hj ih =>
    obtain ⟨t, h, hc, hl, hs⟩ := ih
    refine ⟨(v j, [l j]) :: t, ?_, ?_, ?_, ?_⟩
    · intro U
      rw [Finset.sum_insert hj, ← h U]
      simp [fieldStation]
    · intro σ n B
      rw [Finset.sum_insert hj, ← hc σ n B]
      norm_num [stationCost]
    · simp [hl, hj]
    · intro c hmem
      rcases List.mem_cons.mp hmem with rfl | ht
      · rfl
      · exact hs c ht

theorem waveStation (q : Finset ℕ) (v : S → ℕ → K) :
    ∃ terms : S → List (K × List (S × ↥q)),
      (∀ (U : S × ↥q → Matrix X X K) (a : S),
        fieldStation U (terms a) = ∑ j : ↥q, v a j • U (a,j)) ∧
      (∀ (σ : K →+* ℂ) (n : ℕ) (B R : ℝ), 0 ≤ B →
        (∀ a k, ‖σ (v a k)‖ ≤ R) → ∀ a,
        stationCost n B ((terms a).map fun c => (σ c.1, c.2)) ≤
          (q.card : ℝ) * (R * ((n : ℝ) * 2 * B))) ∧
      ∀ a, (terms a).length = q.card ∧ ∀ c ∈ terms a, c.2.length = 1 := by
  choose t h hc hl hs using fun a : S =>
    waveTerms (X := X) (Finset.univ : Finset ↥q) (fun j => v a j) (fun j => (a,j))
  refine ⟨t, fun U a => h a U, ?_, fun a => ⟨by simpa using hl a, hs a⟩⟩
  intro σ n B R hb hr a
  rw [hc a σ n B]
  refine (Finset.sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_right (hr a (j : ↥q)) (by positivity : 0 ≤ (n : ℝ) * 2 * B))).trans ?_
  simp

end Q484.Upper

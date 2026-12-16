import Q484.Tensor.WordMap
import Q484.Compression.BoundedSelection

namespace Q484.Tensor
open Q484.Compression

variable {L X S E : Type*} [Fintype X] [DecidableEq X]

/-- Occurrence numbers retain multiplicities even when words coincide. -/
noncomputable def actualTerm (t : List (ℂ × List L)) (k : ℕ) :=
  t[k]?.getD (0, [])

theorem actualStationSum (B : L → Matrix X X ℂ) (t : List (ℂ × List L)) (i j : X) :
    station B t i j = ∑ k ∈ Finset.range t.length,
      (actualTerm t k).1 * (((actualTerm t k).2.map B).prod i j) := by
  induction t with
  | nil => simp [station]
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    unfold station at ih ⊢
    simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, ih, actualTerm, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    exact add_comm _ _

/-- Empty words contribute an identity terminal matrix. -/
theorem actualModelStation (B : L → Matrix X X ℂ) (t : List (ℂ × List L))
    (c : Matrix X X ℂ) :
    station B t + c = weightedWords (Finset.range t.length)
      (fun k => (actualTerm t k).1) c (fun k => (actualTerm t k).2) B (fun _ => 1) := by
  ext i j
  simp only [Matrix.add_apply, actualStationSum, weightedWords, Matrix.of_apply, Matrix.mul_one]
  exact add_comm _ _

/-- For a nonempty word use an actual last letter as the terminal operator. -/
theorem actualLastLetter [Inhabited L] (t : List (ℂ × List L))
    (hne : ∀ a ∈ t, a.2 ≠ []) :
    ∃ (initial : ℕ → List L) (last : ℕ → L),
      (∀ k ∈ Finset.range t.length, (actualTerm t k).2 = initial k ++ [last k]) ∧
      ∀ (B : L → Matrix X X ℂ) (c : Matrix X X ℂ),
        station B t + c = weightedWords (Finset.range t.length)
          (fun k => (actualTerm t k).1) c initial B (fun k => B (last k)) := by
  classical
  have split (k : ℕ) : ∃ p : List L, ∃ l : L,
      k ∈ Finset.range t.length → (actualTerm t k).2 = p ++ [l] := by
    by_cases hk : k < t.length
    · have he : actualTerm t k = t[k] := by simp [actualTerm, hk]
      have hn := hne t[k] (List.getElem_mem hk)
      exact ⟨t[k].2.dropLast, t[k].2.getLast hn, fun _ =>
        by rw [he, List.dropLast_append_getLast]⟩
    · exact ⟨[], default, fun h => (hk (Finset.mem_range.mp h)).elim⟩
  choose p l hp using split
  refine ⟨p, l, fun k hk => hp k hk, ?_⟩
  intro B c
  ext i j
  rw [Matrix.add_apply, actualStationSum, add_comm]
  simp only [weightedWords, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [hp k hk, List.map_append, List.map_singleton, List.prod_append,
    List.prod_singleton]

/-- Rewrite the complete chain, with an arbitrary fixed correction per station. -/
theorem actualModelChain (B : L → Matrix X X ℂ) (terms : S → List (ℂ × List L))
    (c : S → Matrix X X ℂ) (w : List S) (out : Matrix E X ℂ) (input : Matrix X E ℂ) :
    out * (w.map fun s => station B (terms s) + c s).prod * input =
    out * (w.map fun s => weightedWords (Finset.range (terms s).length)
      (fun k => (actualTerm (terms s) k).1) (c s)
      (fun k => (actualTerm (terms s) k).2) B (fun _ => 1)).prod * input := by
  simp only [actualModelStation]

end Q484.Tensor


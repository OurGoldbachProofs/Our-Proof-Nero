import Q484.Tensor.Chain

namespace Q484.Smooth

open Q484.Tensor

/-- The subset word from line 516. The omitted first shift reverses
    each remaining sign, hence inverts the corresponding product. -/
noncomputable def wordPhase : ℕ → (List Bool → ℂ) → ℂ
  | 0, f => Complex.exp (f [])
  | n + 1, f => wordPhase n (fun t => f (true :: t)) *
      (wordPhase n (fun t => f (false :: t)))⁻¹

theorem wordPhase_exp (n : ℕ) (f : List Bool → ℂ) :
    wordPhase n f = Complex.exp (chainDifference n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [wordPhase, chainDifference, ih, ih, sub_eq_add_neg, Complex.exp_add,
      Complex.exp_neg]

/-- Each index is an expanded tensor coordinate. Several coordinates
    may belong to the targeted selection. All others have a missing slot. -/
theorem wordPhase_selection {ι : Type*} (s : Finset ι) (full : ι → Prop)
    [DecidablePred full] (n : ℕ) (a : ι → ℂ) (xs : ι → List (ℂ × ℂ))
    (hlen : ∀ i ∈ s, (xs i).length = n)
    (hmiss : ∀ i ∈ s, ¬ full i → ∃ x : ℂ, (x, x) ∈ xs i) :
    wordPhase n (fun t => ∑ i ∈ s, a i * chainMonomial (xs i) t) =
      Complex.exp (∑ i ∈ s.filter full,
        a i * ((xs i).map (fun x => x.2 - x.1)).prod) := by
  rw [wordPhase_exp, chainDifference_sum s n
    (fun i t => a i * chainMonomial (xs i) t), Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← hlen i hi]
  by_cases h : full i
  · rw [if_pos h, chainDifference_monomial]
  · obtain ⟨x, hx⟩ := hmiss i hi h
    rw [if_neg h, chainDifference_missing (xs i) (a i) x hx]

theorem wordPhase_shift {ι : Type*} (s : Finset ι) (full : ι → Prop)
    [DecidablePred full] (n : ℕ) (a : ι → ℂ) (xs : ι → List (ℂ × ℂ))
    (hlen : ∀ i ∈ s, (xs i).length = n)
    (hmiss : ∀ i ∈ s, ¬ full i → ∃ x : ℂ, (x, 0) ∈ xs i) :
    wordPhase n (fun t => ∑ i ∈ s, a i *
      chainMonomial ((xs i).map (fun x => (x.1, x.1 + x.2))) t) =
      Complex.exp (∑ i ∈ s.filter full, a i * ((xs i).map Prod.snd).prod) := by
  have h := wordPhase_selection s full n a
    (fun i => (xs i).map (fun x => (x.1, x.1 + x.2)))
    (fun i hi => by simpa using hlen i hi)
    (fun i hi hn => by
      obtain ⟨x, hx⟩ := hmiss i hi hn
      exact ⟨x, List.mem_map.mpr ⟨(x, 0), hx, by simp⟩⟩)
  simpa [List.map_map, Function.comp_def] using h

end Q484.Smooth

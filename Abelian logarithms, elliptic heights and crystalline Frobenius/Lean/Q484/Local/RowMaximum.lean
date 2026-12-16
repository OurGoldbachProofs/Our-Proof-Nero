import Mathlib

namespace Q484.Local
open NumberField
variable {F J : Type*} [Field F] [NumberField F] [Fintype J] {t : ℕ}
  (z : Fin t → J → F)

noncomputable def rowMaximum (v : F → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun ij : Option (Fin t × J) => ij.elim 1 (fun p => v (z p.1 p.2)))

lemma rowMaximum_one (v : F → ℝ) : 1 ≤ rowMaximum z v :=
  Finset.le_sup' (fun ij : Option (Fin t × J) => ij.elim 1 (fun p => v (z p.1 p.2)))
    (Finset.mem_univ none)

lemma rowMaximum_le (v : F → ℝ) (i : Fin t) (j : J) : v (z i j) ≤ rowMaximum z v :=
  Finset.le_sup' (fun ij : Option (Fin t × J) => ij.elim 1 (fun p => v (z p.1 p.2)))
    (Finset.mem_univ (some (i,j)))

lemma rowMaximum_cases (v : F → ℝ) :
    rowMaximum z v = 1 ∨ ∃ i j, rowMaximum z v = v (z i j) := by
  obtain ⟨ij,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ij : Option (Fin t × J) => ij.elim 1 (fun p => v (z p.1 p.2)))
  rcases ij with _ | ⟨i,j⟩
  · exact Or.inl he
  · exact Or.inr ⟨i,j,he⟩

lemma rowMaximum_log (v : F → ℝ) (f : Fin t → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hb : ∀ i j, Real.log (v (z i j)) ≤ f i) :
    Real.log (rowMaximum z v) ≤ ∑ i, f i := by
  rcases rowMaximum_cases z v with h | ⟨i,j,h⟩
  · rw [h,Real.log_one]
    exact Finset.sum_nonneg fun i _ => hf i
  · rw [h]
    exact (hb i j).trans (Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ i))

noncomputable def rowMf (v : FinitePlace F) := rowMaximum z v
noncomputable def rowMa (v : InfinitePlace F) := rowMaximum z v

lemma rowMf_value (v : FinitePlace F) : ∃ x : F, x ≠ 0 ∧ v x = rowMf z v := by
  rcases rowMaximum_cases z v with h | ⟨i,j,h⟩
  · exact ⟨1,one_ne_zero,(map_one v).trans h.symm⟩
  · refine ⟨z i j,?_,h.symm⟩
    intro he
    have hm := rowMaximum_one z v
    rw [h,he,map_zero] at hm
    norm_num at hm

lemma rowMf_finite : (rowMf z).HasFiniteMulSupport := by
  have hf (ij : Fin t × J) : Set.Finite {v : FinitePlace F | 1 < v (z ij.1 ij.2)} := by
    by_cases h : z ij.1 ij.2 = 0
    · simp [h, show ¬ (1 : ℝ) < 0 by norm_num]
    · exact (show Set.Finite {v : FinitePlace F | v (z ij.1 ij.2) ≠ 1} from
        FinitePlace.hasFiniteMulSupport h).subset fun v hv => ne_of_gt hv
  apply (Set.finite_iUnion hf).subset
  intro v hv
  change rowMaximum z v ≠ 1 at hv
  obtain ⟨i,j,h⟩ := (rowMaximum_cases z v).resolve_left hv
  refine Set.mem_iUnion.mpr ⟨(i,j),?_⟩
  change 1 < v (z i j)
  rw [← h]
  exact lt_of_le_of_ne (rowMaximum_one z v) (Ne.symm hv)

lemma rowMa_bound (v : InfinitePlace F) (i : Fin t) (j : J) :
    ‖v.embedding (z i j)‖ ≤ rowMa z v := by
  rw [InfinitePlace.norm_embedding_eq]
  exact rowMaximum_le z v i j

lemma rowMa_log (v : InfinitePlace F) (a : Fin t → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i j, Real.log ‖v.embedding (z i j)‖ ≤ a i) :
    Real.log (rowMa z v) ≤ ∑ i, a i := by
  apply rowMaximum_log z v a ha
  simpa only [InfinitePlace.norm_embedding_eq] using hb

end Q484.Local


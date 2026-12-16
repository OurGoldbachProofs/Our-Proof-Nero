import Q484.Tensor.WordMap
import Q484.Smooth.TensorCorrection

namespace Q484.Tensor
open Q484.Smooth Matrix
open scoped Classical
noncomputable section

variable {R I W : Type*} [Fintype R] {d J T : ℕ}

theorem jetParallelMul (u v : R → List (Fin d)) :
    tensorJetWord ℂ J u * tensorJetWord ℂ J v =
      tensorJetWord ℂ J (fun r => u r ++ v r) := by
  ext a b : 1
  simp only [tensorJetWord, Matrix.mul_apply, Matrix.of_apply, List.map_append,
    List.prod_append, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : R => JetIndex d J)
    (fun r x => ((u r).map (jetPartial ℂ J)).prod (a r) x *
      ((v r).map (jetPartial ℂ J)).prod x (b r))).symm

theorem jetParallelProd (l : List (R → List (Fin d))) :
    (l.map (tensorJetWord ℂ J)).prod =
      tensorJetWord ℂ J (fun r => l.flatMap fun u => u r) := by
  induction l with
  | nil =>
    ext a b : 1
    simp only [List.map_nil, List.prod_nil, tensorJetWord, Matrix.of_apply, List.flatMap_nil]
    by_cases h : a = b
    · subst b
      simp
    · obtain ⟨r, hr⟩ := Function.ne_iff.mp h
      rw [Matrix.one_apply_ne h]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ r)
      exact Matrix.one_apply_ne hr
  | cons u l ih =>
    rw [List.map_cons, List.prod_cons, ih, jetParallelMul]
    simp only [List.flatMap_cons]

/-- The weighted station and its diagonal action share all terminal rows. -/
theorem jetWeightedWords_rank [Fintype I] (s : Finset W)
    (l : W → List (R → List (Fin d))) (w : W → ℂ)
    (hw : ∀ k ∈ s, ∀ r, ((l k).flatMap fun u => u r).length ≤ T)
    (z : I → R → Fin d → ℂ) (c : W → I → ℂ) (hd : 0 < d)
    (C : Matrix (R → JetIndex d J) I ℂ) :
    let E : W → Matrix (R → JetIndex d J) I ℂ :=
      fun k => Matrix.of fun a i => c k i * tensorJetColumn J (z i) a
    let B : Matrix (R → JetIndex d J) I ℂ := Matrix.of fun a i =>
      C a i + ∑ k ∈ s, w k * c k i *
        ((∏ r, (((l k).flatMap fun u => u r).map (z i r)).prod) *
          tensorJetColumn J (z i) a)
    J * (weightedWords s w C l (tensorJetWord ℂ J) E - B).rank ≤
      Fintype.card R * d * T * Fintype.card (R → JetIndex d J) := by
  intro E B
  let words := fun k r => (l k).flatMap fun u => u r
  let A : Matrix (R → JetIndex d J) I ℂ := Matrix.of fun a i =>
    ∑ k ∈ s, w k * c k i * ((tensorJetWord ℂ J (words k) *ᵥ tensorJetColumn J (z i)) a -
      (∏ r, ((words k r).map (z i r)).prod) * tensorJetColumn J (z i) a)
  have heq : weightedWords s w C l (tensorJetWord ℂ J) E - B = A := by
    ext a i : 1
    simp only [weightedWords, Matrix.sub_apply, Matrix.of_apply, A, B,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [jetParallelProd]
    have hmul (M : Matrix (R → JetIndex d J) (R → JetIndex d J) ℂ) :
        (M * E k) a i = c k i * (M *ᵥ tensorJetColumn J (z i)) a := by
      simp only [Matrix.mul_apply, E, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _
    rw [hmul]
    unfold words
    ring
  rw [heq]
  exact tensorJetCorrection (J := J) s words hw z (fun k i => w k * c k i) hd

end
end Q484.Tensor


import SymStationaryGrid
namespace SymPrime

theorem box_cover {r : ℕ} (a b : Fin r → ℝ) (h : ∀ i,a i < b i) :
    ∃ t : ℝ, 0 < t ∧ ∃ S : Finset (Fin r → ℝ),
      (S.card:ℝ)*t^r ≤ 2^r*∏ i, (b i-a i) ∧
      ∀ x : Fin r → ℝ, (∀ i, x i ∈ Set.Ioo (a i) (b i)) → ∃ y ∈ S, ∀ i, |x i-y i|<t := by
  classical
  have width : ∃ t : ℝ, 0 < t ∧ ∀ i, t ≤ b i - a i := by
    by_cases ne : (Finset.univ : Finset (Fin r)).Nonempty
    · obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => b i - a i) ne
      exact ⟨_, sub_pos.mpr (h i), fun j => hi j (Finset.mem_univ j)⟩
    · exact ⟨1,one_pos,fun i => (ne ⟨i,Finset.mem_univ i⟩).elim⟩
  obtain ⟨t,ht,le⟩ := width
  choose S size cover using fun i => grid_cover (a i) (b i) t ht (le i)
  refine ⟨t,ht,Fintype.piFinset S,?_,?_⟩
  · have bound (s : Finset (Fin r)) :
        (∏ i ∈ s, ((S i).card : ℝ)*t) ≤ ∏ i ∈ s, 2 * (b i - a i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (size i) ih (Finset.prod_nonneg fun _ _ => by positivity)
          (mul_nonneg (by norm_num) (sub_nonneg.mpr (h i).le))
    have prod := bound Finset.univ
    simpa [Fintype.card_piFinset,Finset.prod_mul_distrib] using prod
  · intro x hx
    choose y hy close using fun i => cover i (x i) (hx i)
    exact ⟨y,Fintype.mem_piFinset.mpr hy,close⟩
#print axioms box_cover
end SymPrime

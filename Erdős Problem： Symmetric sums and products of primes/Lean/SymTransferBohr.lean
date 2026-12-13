import SymBase

open scoped ENNReal Classical
namespace SymTransfer
theorem orbit_syndetic {G : Type} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G]
    (l : G) {U : Set G} (hu : IsOpen U) (hz : 0 ∈ U) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ i : ℕ, n ≤ i ∧ i ≤ n+C ∧ i • l ∈ U := by
  let O : ℕ → Set G := fun j => {x | x - j • l ∈ U}
  have cover : closure (Set.range (fun j : ℕ => j • l)) ⊆ ⋃ j, O j := by
    intro x hx
    obtain ⟨_,hy,j,rfl⟩ := mem_closure_iff.mp hx {y | x - y ∈ U}
      (hu.preimage (continuous_const.sub continuous_id)) (by simpa)
    exact Set.mem_iUnion.mpr ⟨j,hy⟩
  obtain ⟨s,hs⟩ := (isClosed_closure.isCompact).elim_finite_subcover O
    (fun j => hu.preimage (continuous_id.sub continuous_const)) cover
  let C := s.sup id
  refine ⟨C,fun n => ?_⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hs (subset_closure (Set.mem_range_self (n+C))))
  obtain ⟨hj,hm⟩ := Set.mem_iUnion.mp hj
  have h : j ≤ C := Finset.le_sup (f := id) hj
  refine ⟨n+C-j,by omega,by omega,?_⟩
  have eq : (n+C-j) • l = (n+C) • l - j • l := by
    rw [eq_sub_iff_add_eq, ← add_nsmul, Nat.sub_add_cancel (by omega : j ≤ n+C)]
  rw [eq]
  exact hm

theorem harmonic_shift {A B : Set ℕ} {C : ℕ}
    (h : ∀ n ∈ A, 1 ≤ n → ∃ i ∈ B, n ≤ i ∧ i ≤ n+C)
    (fin : (∑' n : ℕ, if n ∈ B then (n : ℝ≥0∞)⁻¹ else 0) < ⊤)
    (zero : 0 ∉ A) :
    (∑' n : ℕ, if n ∈ A then (n : ℝ≥0∞)⁻¹ else 0) < ⊤ := by
  let f : ℕ → ℝ≥0∞ := fun n => if n ∈ B then (n : ℝ≥0∞)⁻¹ else 0
  have bound (n : ℕ) : (if n ∈ A then (n : ℝ≥0∞)⁻¹ else 0) ≤
      ∑ j ∈ Finset.range (C+1), ((C:ℝ≥0∞)+1) * f (n+j) := by
    split
    · next ha =>
      have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; contradiction)
      obtain ⟨i,hb,a,b⟩ := h n ha hn
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => ((C:ℝ≥0∞)+1) * f (n+j))
        (fun j _ => bot_le) (Finset.mem_range.mpr (show i-n < C+1 by omega)))
      rw [Nat.add_sub_of_le a,show f i = (i:ℝ≥0∞)⁻¹ by simp [f,hb]]
      apply (ENNReal.inv_le_iff_le_mul (by simp [show n ≠ 0 by omega]) (by simp [show n ≠ 0 by omega])).mpr
      rw [← mul_assoc]
      have hi : i ≠ 0 := by omega
      conv_lhs => rw [← ENNReal.mul_inv_cancel (a := (i:ℝ≥0∞)) (by simp [hi]) (by simp)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i ≤ n*(C+1) by nlinarith)) bot_le
    · exact bot_le
  refine lt_of_le_of_lt (tsum_le_tsum bound) ?_
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (by simp) ((tsum_comp_le_tsum_of_injective
    (f := fun n : ℕ => n+j) (fun _ _ h => Nat.add_right_cancel h) f).trans_lt fin)
theorem syndetic {R : Set ℕ} (h : SymPrime.Bohr R) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ i ∈ R, n ≤ i ∧ i ≤ n+C := by
  obtain ⟨m,l,U,hu,hz,hr⟩ := h
  obtain ⟨C,hC⟩ := orbit_syndetic l hu hz
  refine ⟨C,fun n hn => ?_⟩
  obtain ⟨i,hi,hi',hm⟩ := hC n
  exact ⟨i,(hr i).mpr ⟨by omega,hm⟩,hi,hi'⟩

#print axioms syndetic
#print axioms harmonic_shift
end SymTransfer


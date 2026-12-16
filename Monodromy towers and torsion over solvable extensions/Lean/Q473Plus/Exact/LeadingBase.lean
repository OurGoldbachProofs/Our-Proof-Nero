import Q473Plus.Exact.LeadingBlocks
namespace Q473Plus.Exact.Words
open Matrix Q473Plus.Surface
variable {p n t : ℕ} [Fact p.Prime]

theorem deep_signed (hn : 0 < n) (Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ_[p]) :
    (p : ℤ_[p])^(t/n+12) • Y ∈ weightedError p n signedWeight (t+8*n) := by
  apply (weightedError_mem hn).mpr
  intro i j
  refine ⟨t/n+12,?_,⟨Y i j,rfl⟩⟩
  rw [← Nat.cast_mul,Nat.mul_add]
  have h := Nat.div_add_mod t n
  have := Nat.mod_lt t hn
  have a := signed_bound i
  have b := signed_bound j
  omega

theorem leading_base (hn : 0 < n) (ht : 30*n ≤ t)
    (X : Matrix (Fin n) (Fin n) ℤ_[p]) (hx : X ∈ weightSL (p : ℤ_[p]) n t) :
    ∃ g : blockGSp ℤ_[p] n, leadingTerm (blockGSp ℤ_[p] n).subtype n signedWeight
        t (8*n) g (lieBlocks ℤ_[p] n X) := by
  obtain ⟨u,hu,Y,hy⟩ := unit_one_weight ht hx
  let g := blockSimilitude ℤ_[p] n u
  have a : g.val.val - 1 - lieBlocks ℤ_[p] n X =
      (p : ℤ_[p])^(t/n+12) • fromBlocks (0 : Matrix (Fin n) (Fin n) ℤ_[p]) 0 0 Y.transpose := by
    change fromBlocks u.val 0 0 (u⁻¹).val.transpose - 1 - fromBlocks X 0 0 (-X.transpose) = _
    rw [hu]
    apply Matrix.ext; rintro (i|i) (j|j) <;> simp [Matrix.one_apply]
    all_goals
      have e := congrArg (fun M => M j i) hy
      simp [Matrix.one_apply,eq_comm] at e ⊢
      simpa [sub_neg_eq_add] using e
  have b : (g⁻¹).val.val - 1 + lieBlocks ℤ_[p] n X =
      (p : ℤ_[p])^(t/n+12) • fromBlocks Y 0 0 (0 : Matrix (Fin n) (Fin n) ℤ_[p]) := by
    change fromBlocks (u⁻¹).val 0 0 u.val.transpose - 1 + fromBlocks X 0 0 (-X.transpose) = _
    rw [hu]
    apply Matrix.ext; rintro (i|i) (j|j) <;> simp [Matrix.one_apply,eq_comm]
    all_goals
      have e := congrArg (fun M => M i j) hy
      simp [Matrix.one_apply,eq_comm] at e
      first | exact e | abel
  have l : lieBlocks ℤ_[p] n X ∈ weightedError p n signedWeight t :=
    cost_blocks hn (fun i j => ⟨hx.2 i j,dvd_neg.mpr (hx.2 j i)⟩)
  have da := a.symm ▸ deep_signed (p := p) (t := t) hn
    (fromBlocks (0 : Matrix (Fin n) (Fin n) ℤ_[p]) 0 0 Y.transpose)
  have db := b.symm ▸ deep_signed (p := p) (t := t) hn
    (fromBlocks Y 0 0 (0 : Matrix (Fin n) (Fin n) ℤ_[p]))
  refine ⟨g,⟨?_,?_⟩,da⟩
  · exact (Submodule.sub_mem_iff_left _ l).mp (weightedError_anti (Nat.le_add_right t _) da)
  · exact (Submodule.add_mem_iff_left _ l).mp (weightedError_anti (Nat.le_add_right t _) db)
end Q473Plus.Exact.Words

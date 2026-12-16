import Q484.Spectral.SweepMesh

namespace Q484.Spectral

theorem sweepMesh_nonempty_type {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    Nonempty ↥(sweepMesh B δ) := by
  obtain ⟨p,hp⟩ := sweepMesh_nonempty hB hδ
  exact ⟨⟨p,hp⟩⟩

theorem sweepMesh_nontrivial {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    Nontrivial ↥(sweepMesh B δ) := by
  have h0 := sweepSnap_mem (B := B) hδ (0,0) (by simpa using hB.le) (by simpa using hB.le)
  have h1 := sweepSnap_mem (B := B) hδ (-B,0)
    (by simp [abs_of_pos hB]) (by simpa using hB.le)
  refine ⟨⟨⟨_,h1⟩, ⟨_,h0⟩, ?_⟩⟩
  intro he
  have hx := congrArg (fun p : ↥(sweepMesh B δ) => p.val.1) he
  have hn : (⌊-B / δ⌋ : ℝ) < 0 :=
    (Int.floor_le _).trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos hB) hδ)
  exact (mul_neg_of_neg_of_pos hn hδ).ne (by simpa [sweepSnap] using hx)

theorem sweepMesh_zero (δ : ℝ) : sweepMesh 0 δ = {(0,0)} := by
  simp [sweepMesh]

theorem sweepMesh_nontrivial_of_injective {r : ℕ} [Nontrivial (Fin r)]
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hx : Function.Injective x)
    {δ : ℝ} (hδ : 0 < δ) :
    Nontrivial ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin r)
  have hn : ∃ a, x a ≠ 0 := by
    by_contra! h
    exact hij (hx ((h i).trans (h j).symm))
  obtain ⟨a, ha⟩ := hn
  apply sweepMesh_nontrivial _ hδ
  apply add_pos_of_nonneg_of_pos (norm_nonneg _)
  exact (norm_pos_iff.mpr ha).trans_le
    (Finset.single_le_sum (f := fun j => ‖x j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ a))

end Q484.Spectral

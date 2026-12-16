import Q484.Stopping.Insertion
import Q484.Stopping.ColumnBasis
import Q484.Stopping.RowBasis
import Q484.Stopping.Cofactor

namespace Q484.Stopping

theorem stage_distance {κ : Type*} [Fintype κ]
    (S : Set (κ → ℤ)) (h : κ → ℂ) (H : ℕ → ℤ) (ε : ℕ → ℝ)
    (j R : ℕ) (δ : ℝ) (hs : ∀ g ∈ S, integralForm ℂ g h = 0)
    (hb : ∀ g ∈ stageForms S h H ε j, ∀ a, (g a).natAbs ≤ R)
    (hδ : 0 ≤ δ) (he : ∀ l < j, ε l ≤ δ) :
    ∃ v ∈ equationSpace ℂ (stageForms S h H ε j), ‖h - v‖ ≤
      (Fintype.card κ : ℝ) * (((Fintype.card κ).factorial : ℝ) *
        ((R : ℝ)+1) ^ Fintype.card κ * δ) := by
  classical
  obtain ⟨n,f,hf,hli,hspan⟩ := rowBasis (stageForms S h H ε j)
  obtain ⟨e,heq⟩ := integralForm_column_basis f hli
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i a => f i (e a)
  have hne : A.det ≠ 0 := by
    intro hz
    apply heq
    change (A.map (Int.castRingHom ℂ)).det = 0
    have hdet : (Int.castRingHom ℂ) A.det = (A.map (Int.castRingHom ℂ)).det :=
      (Int.castRingHom ℂ).map_det A
    rw [← hdet, hz, map_zero]
  obtain ⟨hd,ha⟩ := pivot_cofactor_bounds A R hne (fun i a => hb _ (hf i) (e a))
  have hsp : ∀ g ∈ stageForms S h H ε j,
      integralForm ℂ g ∈ Submodule.span ℂ (Set.range (fun i => integralForm ℂ (f i))) := by
    rw [hspan]
    exact fun g hg => Submodule.subset_span ⟨g,hg,rfl⟩
  obtain ⟨v,hv,herr⟩ := stage_correction S h H ε j f hf hs hsp (insertPivot e)
    (A.map (Int.castRingHom ℂ)) (insertPivot_matrix f e) (insertPivot_norm e) hd
    ((n.factorial : ℝ) * ((R : ℝ)+1)^n) δ (by positivity) hδ he ha
  have hn : n ≤ Fintype.card κ := by simpa using Fintype.card_le_of_embedding e
  refine ⟨v,hv,herr.trans ?_⟩
  rw [Fintype.card_fin]
  exact mul_le_mul (Nat.cast_le.mpr hn)
    (mul_le_mul_of_nonneg_right (mul_le_mul
      (Nat.cast_le.mpr (Nat.factorial_le hn))
      (pow_le_pow_right₀ (by simp) hn) (by positivity) (by positivity)) hδ)
    (by positivity) (by positivity)

end Q484.Stopping

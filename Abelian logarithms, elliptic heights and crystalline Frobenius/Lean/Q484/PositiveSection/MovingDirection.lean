import Q484.Tensor.JetStation
import Q484.General.MovingDirection

namespace Q484.PositiveSection
open MvPolynomial Q484.Criterion Q484.Readout Q484.Main Q484.Tensor NumberField
open scoped Classical

private theorem movingRatCast (F : Type) [Field F] [NumberField F] (q : ℚ) :
    algebraMap ℚ F q = (q : F) := by
  simp

private theorem clearMovingRat (F : Type) [Field F] [NumberField F]
    (q : ℚ) (c : ℕ) (hc : q.den ∣ c) :
    (c : F) * algebraMap ℚ F q ∈ integralClosure ℤ F := by
  obtain ⟨t, rfl⟩ := hc
  have h : (q.den : F) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have e : ((q.den * t : ℕ) : F) * algebraMap ℚ F q =
      algebraMap ℤ F (q.num * (t : ℤ)) := by
    rw [movingRatCast, Rat.cast_def, algebraMap_int_eq]
    change _ = ((q.num * (t : ℤ) : ℤ) : F)
    push_cast
    field_simp <;> ring
  rw [e]
  exact (integralClosure ℤ F).algebraMap_mem _

variable {V : Type} [Fintype V] [DecidableEq V]

theorem movingDirectionBounds (k : ℕ) (s : Finset (V → ℤ)) (f : MvPolynomial V ℚ) :
    ∃ c : ℕ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧
    ∀ (F : Type) [Field F] [NumberField F], ∀ a ∈ s, ∀ w : Fin k → Letter V,
      (jetCoefficients F k a f w).totalDegree ≤ jetStationDegree k a f ∧
      ∀ m, (c : F) * (jetCoefficients F k a f w).coeff m ∈ integralClosure ℤ F ∧
        ∀ σ : F →+* ℂ, ‖σ ((jetCoefficients F k a f w).coeff m)‖ ≤ B := by
  let P := fun (a : V → ℤ) (w : Fin k → Letter V) =>
    jetTensor k (fun i => (a i : ℚ)) (jetDirection V ℚ) f w
  let S : Finset ℚ := insert 0 (s.biUnion fun a =>
    Finset.univ.biUnion fun w => (P a w).support.image fun m => (P a w).coeff m)
  refine ⟨∏ q ∈ S, q.den, Finset.prod_pos (fun q _ => q.den_pos),
    1 + ∑ q ∈ S, ‖(q : ℂ)‖, le_add_of_nonneg_right (by positivity), ?_⟩
  intro F _ _ a ha w
  constructor
  · unfold jetCoefficients jetStationDegree
    simp only [totalDegree, support_map_of_injective _ (algebraMap ℚ F).injective]
    exact Finset.le_sup (f := fun u => (P a u).totalDegree) (Finset.mem_univ w)
  intro m
  have hm : (P a w).coeff m ∈ S := by
    by_cases h : (P a w).coeff m = 0
    · rw [h]
      exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, ha,
      Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨m, mem_support_iff.mpr h, rfl⟩⟩⟩)
  rw [jetCoefficients, coeff_map]
  constructor
  · exact clearMovingRat F _ _ (Finset.dvd_prod_of_mem Rat.den hm)
  intro σ
  rw [movingRatCast, map_ratCast]
  exact (Finset.single_le_sum (f := fun q : ℚ => ‖(q : ℂ)‖)
    (fun _ _ => norm_nonneg _) hm).trans (le_add_of_nonneg_left zero_le_one)

end Q484.PositiveSection

#print axioms Q484.PositiveSection.movingDirectionBounds

namespace Q484.PositiveSection
open Q484.General Q484.Compression
open scoped Classical

theorem movingDirectionEntry {R α γ : Type*} [CommRing R] [Fintype α] [Fintype γ]
    (β : Type*) [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq γ] (h : (α → γ) → R)
    (P : R → Prop) (h0 : P 0) (h1 : P 1) (hh : ∀ w, P (h w)) :
    ∀ i j, P (movingDirection β h i j) := by
  intro i j
  obtain ⟨x, rfl⟩ := (splitCornerEquiv (fullSelectionIndices α (β × γ))).surjective i
  simp only [movingDirection, expandMatrixRing, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, id_eq]
  cases x <;> cases j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply, Matrix.zero_apply, fullDirectionMatrixRing, Matrix.of_apply]
  · split <;> assumption
  · exact h0
  · exact h0
  · split
    · exact hh _
    · exact h0

end Q484.PositiveSection
#print axioms Q484.PositiveSection.movingDirectionEntry

namespace Q484.PositiveSection
open Q484.General MvPolynomial Q484.Criterion Q484.Readout Q484.Main Q484.Tensor NumberField
open scoped Classical

theorem movingDirectionMatrixBounds {V : Type} [Fintype V] [DecidableEq V]
    (k : ℕ) (s : Finset (V → ℤ)) (f : MvPolynomial V ℚ) :
    ∃ c : ℕ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧
    ∀ (F : Type) [Field F] [NumberField F], ∀ a ∈ s, ∀ (β : Type) [Fintype β] [DecidableEq β],
    ∀ i j, let p := movingDirection β (jetCoefficients F k a f) i j
           p.totalDegree ≤ jetStationDegree k a f ∧
           ∀ m, (c : F) * p.coeff m ∈ (integralClosure ℤ F).toSubring ∧
             ∀ σ : F →+* ℂ, ‖σ (p.coeff m)‖ ≤ B := by
  obtain ⟨c, hc, B, hB, h⟩ := movingDirectionBounds k s f
  refine ⟨c, hc, B, hB, ?_⟩
  intro F _ _ a ha β _ _
  refine movingDirectionEntry β (jetCoefficients F k a f)
    (fun p => p.totalDegree ≤ jetStationDegree k a f ∧
     ∀ m, (c : F) * p.coeff m ∈ (integralClosure ℤ F).toSubring ∧
       ∀ σ : F →+* ℂ, ‖σ (p.coeff m)‖ ≤ B) ?_ ?_ (h F a ha)
  · simp [zero_le_one.trans hB]
  · refine ⟨by simp, fun m => ?_⟩
    rw [coeff_one]
    split <;> simp [hB, zero_le_one.trans hB]

end Q484.PositiveSection
#print axioms Q484.PositiveSection.movingDirectionMatrixBounds


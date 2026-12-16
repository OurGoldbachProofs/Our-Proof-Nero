import Q473Plus.Cad.TowerCharts
import Q473Plus.Effect.ProjectiveSections
open UniformBombieriLang.BirationalTypes MvPolynomial Set Filter
namespace Q473Plus.Cad
variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] {n : ℕ}
theorem target_coordinates (ξ : Fin n → L) (gen : IntermediateField.adjoin k (range ξ) = ⊤)
    (W : IntermediateField k L) (gt : GeneralType k W) :
    ∃ (m : ℕ) (w : Fin m → L), (∀ i, ∃ a b : MvPolynomial (Fin n) k,
      aeval ξ b ≠ 0 ∧ w i = aeval ξ a / aeval ξ b) ∧
      W = IntermediateField.adjoin k (range w) := by
  classical
  have fg := gt.1
  rw [IntermediateField.fg_top_iff] at fg
  obtain ⟨s,hs⟩ := IntermediateField.essFiniteType_iff.mp fg
  let e := (Fintype.equivFin ↥s).symm
  let w := fun i => (e i).val
  refine ⟨_,w,?_,?_⟩
  · intro i
    obtain ⟨a,b,h⟩ := (IntermediateField.mem_adjoin_range_iff k ξ (w i)).mp
      (by rw [gen]; trivial)
    by_cases hb : aeval ξ b = 0
    · exact ⟨0,1,by simp,by simp [h,hb]⟩
    · exact ⟨a,b,hb,h⟩
  · have he : range w = (s : Set L) := by
      ext x
      exact ⟨by rintro ⟨i,rfl⟩; exact (e i).property,
        fun h => ⟨e.symm ⟨x,h⟩,by simp [w]⟩⟩
    rw [he,hs]

theorem positive_target_stage (v : ℕ → ℝ)
    (pos : 0 < liminf (fun n => (v n : EReal)) atTop)
    (W : ℕ → IntermediateField k L)
    (construct : ∀ j, 0 < v j → (W j).FG ∧ W j ≠ ⊥ ∧
      Q473Plus.Effect.Atlas.ProjectiveSections k (W j)) :
    ∀ᶠ j in atTop, W j ≠ ⊥ ∧ GeneralType k (W j) := by
  filter_upwards [eventually_lt_of_lt_liminf pos] with j hj
  obtain ⟨fg,ne,h⟩ := construct j (by simpa using hj)
  refine ⟨ne,h.general ?_⟩
  rw [IntermediateField.fg_top_iff]
  exact IntermediateField.essFiniteType_iff.mpr fg
end Q473Plus.Cad

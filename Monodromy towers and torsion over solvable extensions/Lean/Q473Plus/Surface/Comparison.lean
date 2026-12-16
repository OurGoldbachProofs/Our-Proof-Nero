import Q473Plus.Surface.Tower
import Q473Plus.Surface.Density
import Q473Plus.Surface.Primary

namespace Q473Plus.Surface
open NormedSpace Q473Plus.Cad Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {A H : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]
    [ContinuousSMul ℤ_[p] A] [Group H]

theorem integral_derived_log (hr : 0 < (expSeries ℚ_[p] A).radius)
    (ι : Matrix (Fin 4) (Fin 4) ℤ_[p] →ₗ[ℤ_[p]] A) (inj : Function.Injective ι)
    (ρ : H →* Aˣ) (U : Subgroup Aˣ)
    (lower : U ≤ ρ.range.topologicalClosure)
    (upper : ρ.range.topologicalClosure ≤ U ⊔ Subgroup.center Aˣ)
    (n : ℕ) (M : Submodule ℤ_[p] (Matrix (Fin 4) (Fin 4) ℤ_[p]))
    (cont : ContinuousOn (fun g : Aˣ => matrixLog hr g.val) (closedLayer U (n+1) : Set Aˣ))
    (image : (fun g : Aˣ => matrixLog hr g.val) '' (closedLayer U (n+1) : Set Aˣ) =
      (M.map ι : Set A)) :
    ∃ log : Subgroup.derivedSeries H (n+1) → Matrix (Fin 4) (Fin 4) ℤ_[p],
      (∀ i, ι (log i) = matrixLog hr (ρ i.val).val) ∧
      Submodule.span ℤ_[p] (Set.range log) = M := by
  let f := fun i : Subgroup.derivedSeries H (n+1) => ρ i.val
  have dense : closure (Set.range f) = (closedLayer U (n+1) : Set Aˣ) := by
    rw [← central_closed_layers lower upper,← closed_derived_image]
    have eq : Set.range f = ((Subgroup.derivedSeries H (n+1)).map ρ : Set Aˣ) := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨y.val,y.property,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨⟨y,hy⟩,rfl⟩
    rw [eq]
    rfl
  have lift (i : Subgroup.derivedSeries H (n+1)) :
      ∃ x ∈ M, ι x = matrixLog hr (ρ i.val).val := by
    change matrixLog hr (ρ i.val).val ∈ (M.map ι : Set A)
    rw [← image]
    exact ⟨f i,by rw [← dense]; exact subset_closure (Set.mem_range_self i),rfl⟩
  choose log mem eq using lift
  refine ⟨log,eq,le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact mem i
  · let T := Submodule.span ℤ_[p] (Set.range log)
    have fg : T.FG := IsNoetherian.noetherian _
    have cl := (Submodule.isCompact_of_fg (fg.map ι)).isClosed
    rw [← dense] at cont
    have sub : (fun g : Aˣ => matrixLog hr g.val) '' closure (Set.range f) ⊆
        (T.map ι : Set A) := by
      apply cont.image_closure.trans
      apply closure_minimal _ cl
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨log i,Submodule.subset_span (Set.mem_range_self i),eq i⟩
    rw [dense,image] at sub
    intro x hx
    obtain ⟨y,hy,ey⟩ := sub (show ι x ∈ M.map ι from ⟨x,hx,rfl⟩)
    exact inj ey ▸ hy

end Q473Plus.Surface

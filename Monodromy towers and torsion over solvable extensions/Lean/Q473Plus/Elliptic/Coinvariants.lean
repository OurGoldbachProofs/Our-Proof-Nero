import Q473Plus.Elliptic.Action

noncomputable section
namespace Q473Plus.Elliptic
open Q473Plus.Exact Matrix
variable {p : ℕ} [Fact p.Prime]

def evaluate (w : Fin 2 → ℤ_[p]) :
    Triple ℚ_[p] →ₗ[ℤ_[p]] (Fin 2 → ℚ_[p]) where
  toFun x := (matrix x).mulVec (integralInclusion w)
  map_add' x y := by
    have he : matrix (x+y) = matrix x + matrix y := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matrix]
      ring
    rw [he,add_mulVec]
  map_smul' a x := by
    have he : matrix (a • x) = a • matrix x := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matrix]
    rw [he,smul_mulVec]
    rfl

theorem act_le (X : Set (Triple ℚ_[p])) (T : Submodule ℤ_[p] (Fin 2 → ℚ_[p])) :
    act (Submodule.span ℤ_[p] X) ≤ T ↔ ∀ x ∈ X, ∀ w, evaluate w x ∈ T := by
  constructor
  · intro h x hx w
    exact h (Submodule.subset_span ⟨x,Submodule.subset_span hx,w,rfl⟩)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,w,rfl⟩
    have he : Submodule.span ℤ_[p] X ≤ T.comap (evaluate w) :=
      Submodule.span_le.mpr (fun y hy => h y hy w)
    exact he hx

theorem image_eq (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[p])) (h : ℕ)
    (x : Subgroup.derivedSeries H h → Triple ℚ_[p])
    (u : Subgroup.derivedSeries H h → (Fin 2 → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin 2 → ℤ_[p]))
    (factor : ∀ g w, evaluate w (x g) =
      integralInclusion (integralTranspose H h g (u g w) - u g w)) :
    (integralCoinvariants H h).map integralInclusion =
      act (Submodule.span ℤ_[p] (Set.range x)) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,integralCoinvariants,differenceLattice,iSup_le_iff]
    intro g
    rintro _ ⟨v,rfl⟩
    obtain ⟨w,rfl⟩ := (u g).surjective v
    change integralInclusion (integralTranspose H h g (u g w) - u g w) ∈
      act (Submodule.span ℤ_[p] (Set.range x))
    rw [← factor]
    exact Submodule.subset_span ⟨x g,Submodule.subset_span ⟨g,rfl⟩,w,rfl⟩
  · apply (act_le _ _).mpr
    rintro _ ⟨g,rfl⟩ w
    rw [factor]
    refine ⟨_,?_,rfl⟩
    exact (le_iSup (fun i => LinearMap.range (integralTranspose H h i - LinearMap.id)) g)
      ⟨u g w,rfl⟩

end Q473Plus.Elliptic

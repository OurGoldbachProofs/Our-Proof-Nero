import Q484.Stopping.Complexify

namespace Q484.Stopping

theorem target_span {κ : Type} [Fintype κ] {F : Set (κ → ℤ)} {w : ℕ}
    (A : Matrix κ (Fin w) ℤ)
    (hQ : equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)))
    (x : κ → ℂ) (hx : x ∈ equationSpace ℂ F) :
    ∃ u : Fin w → ℂ, ∀ g, x g = ∑ i, (A g i : ℂ) * u i := by
  let L := (A.map (Int.castRingHom ℂ)).mulVecLin
  let c : (κ → ℚ) →ₗ[ℚ] (κ → ℂ) :=
    { toFun := fun v i => (v i : ℂ)
      map_add' := by intro v w; funext i; simp
      map_smul' := by intro a v; funext i; simp [Rat.smul_def] }
  have he : equationSpace ℚ F ≤ ((LinearMap.range L).restrictScalars ℚ).comap c := by
    rw [hQ]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (fun y => ((A y i : ℚ) : ℂ)) ∈ LinearMap.range L
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    funext g
    simp [L, Matrix.mulVec, dotProduct, mul_ite]
  have hs : equationSpace ℂ F ≤ LinearMap.range L := by
    rw [equationSpace_complexify]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact he hv
  obtain ⟨u, hu⟩ := hs hx
  refine ⟨u, fun g => ?_⟩
  simpa [L, Matrix.mulVec, dotProduct] using congrFun hu.symm g

end Q484.Stopping

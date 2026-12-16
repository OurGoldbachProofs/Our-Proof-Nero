import Q473Plus.Volume.AffineRegular

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {U : X.Opens} [Nonempty U] {J : Type} (V : J → X.Opens) [∀ j, Nonempty (V j)]

theorem atlas_transfer (hU : IsAffineOpen U)
    (cover : ∀ x : X, x ∈ U → ∃ j, x ∈ V j)
    (a : X.functionFieldˣ) (b : J → X.functionFieldˣ)
    (w : ∀ j, Γ(X, U ⊓ V j))
    (hw : ∀ j, ∀ h : Nonempty ((U ⊓ V j) : X.Opens),
      (↑a : X.functionField) * @Scheme.germToFunctionField X _ (U ⊓ V j) h (w j) =
        ↑(b j))
    (z : X.functionField)
    (hz : ∀ j, ∃ t : Γ(X, V j), z = ↑(b j) * X.germToFunctionField (V j) t) :
    ∃ y : Γ(X, U), z = ↑a * X.germToFunctionField U y := by
  let s : Set Γ(X, U) := {f | Nonempty (X.basicOpen f) ∧ ∃ j, X.basicOpen f ≤ V j}
  letI : ∀ f : s, Nonempty (X.basicOpen f.val) := fun f => f.property.1
  have cov : U ≤ ⨆ f : s, X.basicOpen f.val := by
    intro x hx
    obtain ⟨j, hj⟩ := cover x hx
    obtain ⟨f, hf, hfx⟩ := hU.exists_basicOpen_le (V := V j) ⟨x, hj⟩ hx
    let i : s := ⟨f, ⟨⟨⟨x, hfx⟩⟩, j, hf⟩⟩
    exact (le_iSup (fun i : s => X.basicOpen i.val) i) hfx
  have localize : ∀ f : s, ∃ y : Γ(X, X.basicOpen f.val),
      z / ↑a = X.germToFunctionField (X.basicOpen f.val) y := by
    intro f
    obtain ⟨j, hj⟩ := f.property.2
    have le : X.basicOpen f.val ≤ U ⊓ V j := le_inf (X.basicOpen_le _) hj
    obtain ⟨x⟩ := (inferInstance : Nonempty (X.basicOpen f.val))
    letI : Nonempty ((U ⊓ V j) : X.Opens) := ⟨⟨x.val, le x.property⟩⟩
    obtain ⟨t, ht⟩ := hz j
    refine ⟨X.presheaf.map (homOfLE le).op (w j) * X.presheaf.map (homOfLE hj).op t, ?_⟩
    rw [map_mul, overlap_germ, overlap_germ, ht, ← hw j inferInstance,
      div_eq_iff a.ne_zero]
    ring
  obtain ⟨y, hy⟩ := (affine_regular X hU s cov _).mpr localize
  exact ⟨y, by rw [mul_comm, ← div_eq_iff a.ne_zero]; exact hy⟩

end Q473Plus.Volume.Cartier


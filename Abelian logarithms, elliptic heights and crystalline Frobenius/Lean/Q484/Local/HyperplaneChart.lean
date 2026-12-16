import Q484.Projection.RatioOpen

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart

namespace Q484.Local
noncomputable section

variable {I K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ space I K) (i j : I)

def hyperplaneEq : Γ(X, f ⁻¹ᵁ U K i) :=
  f.app (U K i) (sectionEquiv K i (ratio K i j))

theorem hyperplane_cover : (⨆ k : I, f ⁻¹ᵁ U K k) = ⊤ :=
  f.iSup_preimage_eq_top (cover I K)

theorem hyperplane_affine [IsClosedImmersion f] : IsAffineOpen (f ⁻¹ᵁ U K i) :=
  (affine_U K i).preimage f

theorem hyperplane_basicOpen :
    X.basicOpen (hyperplaneEq f i j) = (f ⁻¹ᵁ U K i) ⊓ (f ⁻¹ᵁ U K j) := by
  unfold hyperplaneEq
  rw [← Scheme.preimage_basicOpen, ratio_basicOpen]
  rfl

variable [AlgebraicGeometry.IsIntegral X]

/-- Non-containment in the hyperplane gives a nonzero local equation on
every nonempty coordinate open, by irreducibility of the source. -/
theorem hyperplane_ne_zero (hi : Nonempty (f ⁻¹ᵁ U K i)) (hn : Nonempty (f ⁻¹ᵁ U K j)) :
    hyperplaneEq f i j ≠ 0 := by
  obtain ⟨x, hx⟩ := nonempty_preirreducible_inter (f ⁻¹ᵁ U K i).isOpen (f ⁻¹ᵁ U K j).isOpen
    ⟨hi.some.val, hi.some.property⟩ ⟨hn.some.val, hn.some.property⟩
  have hm : x ∈ X.basicOpen (hyperplaneEq f i j) := by
    rw [hyperplane_basicOpen]
    exact hx
  intro he
  rw [he, Scheme.basicOpen_zero] at hm
  exact hm

theorem hyperplane_regular (hi : Nonempty (f ⁻¹ᵁ U K i)) (hn : Nonempty (f ⁻¹ᵁ U K j)) :
    Function.Injective (fun a : Γ(X, f ⁻¹ᵁ U K i) => hyperplaneEq f i j * a) := by
  letI : Nonempty (f ⁻¹ᵁ U K i) := hi
  exact fun _ _ h => mul_left_cancel₀ (hyperplane_ne_zero f i j hi hn) h

end
end Q484.Local

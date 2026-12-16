import Q484.Local.HyperplaneChart

open AlgebraicGeometry CategoryTheory Q484.Projection.ProjectiveChart

namespace Q484.Local
noncomputable section

variable {K I : Type} [Field K] {A : Over (Spec (.of K))}
    (J : A.left.IdealSheafData)

/-- The actual closed subscheme over the same ground field, with the
original ideal sheaf and hence with its scheme-theoretic multiplicities. -/
abbrev idealCutObject : Over (Spec (.of K)) :=
  Over.mk (J.subschemeι ≫ A.hom)

def idealCutArrow : idealCutObject (A := A) J ⟶ A :=
  Over.homMk J.subschemeι rfl

instance idealCutArrow_closed : IsClosedImmersion (idealCutArrow (A := A) J).left := by
  change IsClosedImmersion J.subschemeι
  infer_instance

theorem idealCut_kernel (V : A.left.Opens) (hV : IsAffineOpen V)
    (a : Γ(A.left,V)) (ha : J.ideal ⟨V,hV⟩ = Ideal.span {a}) (b : Γ(A.left,V)) :
    (idealCutArrow (A := A) J).left.app V b = 0 ↔ a ∣ b := by
  change b ∈ RingHom.ker (J.subschemeι.app (⟨V,hV⟩ : A.left.affineOpens)).hom ↔ _
  rw [J.ker_subschemeι_app, ha, Ideal.mem_span_singleton]

theorem idealCut_hyperplane (f : A.left ⟶ space I K) [IsClosedImmersion f] (c : I)
    (hJ : ∀ i, J.ideal ⟨f ⁻¹ᵁ U K i, hyperplane_affine f i⟩ =
      Ideal.span {hyperplaneEq f i c}) :
    ∀ i : I, ∀ b : Γ(A.left, f ⁻¹ᵁ U K i),
      (idealCutArrow (A := A) J).left.app (f ⁻¹ᵁ U K i) b = 0 ↔ hyperplaneEq f i c ∣ b :=
  fun i => idealCut_kernel (A := A) J _ (hyperplane_affine f i) _ (hJ i)

theorem idealCut_exists (f : A.left ⟶ space I K) [IsClosedImmersion f] (c : I)
    (hJ : ∀ i, J.ideal ⟨f ⁻¹ᵁ U K i, hyperplane_affine f i⟩ =
      Ideal.span {hyperplaneEq f i c}) :
    ∃ (E : Over (Spec (.of K))) (j : E ⟶ A), IsClosedImmersion j.left ∧
      ∀ i : I, ∀ b : Γ(A.left, f ⁻¹ᵁ U K i),
        j.left.app (f ⁻¹ᵁ U K i) b = 0 ↔ hyperplaneEq f i c ∣ b :=
  ⟨_, idealCutArrow (A := A) J, inferInstance, idealCut_hyperplane (A := A) J f c hJ⟩

end
end Q484.Local

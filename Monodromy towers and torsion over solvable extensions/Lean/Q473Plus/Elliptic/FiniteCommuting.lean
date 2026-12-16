import Q473Plus.TateNatural
import Q473Plus.Elliptic.PlaneScalar
import Q473.ModelBridge.MemberOpen

noncomputable section
namespace Q473Plus.Elliptic
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
variable {K : Type} [Field K] [NumberField K]

theorem finite_commuting (analytic : GeometricUniformisation) (A : AbelianVariety K) :
    ∃ H : Subgroup (Gal K), H.index ≠ 0 ∧ ∀ σ ∈ H, ∀ r : ↥(geometricEndRing A),
      ∀ x : A.Points, r.val (σ • x) = σ • r.val x := by
  obtain ⟨ρ,hρ⟩ := (((analytic_from_geometric_uniformisation analytic).1 K).1 A).integral.faithful
  obtain ⟨hfin,hfree⟩ := end_finite_free ρ hρ
  let α : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →*
      (↥(geometricEndRing A) ≃ₗ[ℤ] ↥(geometricEndRing A)) :=
    endGalois (geometricEndRing A).subtype
    (fun _ _ h => Subtype.ext h) (geometricEndRing_realizes A).stable
  have hop : IsOpen (α.ker : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) := by
    letI : MulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) A.Points :=
      inferInstanceAs (MulAction (Gal K) A.Points)
    exact open_kernel_of_geometric_action
      (G := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (M := A.Points)
      (fun x => A.point_stabilizer_isOpen x) (geometricEndRing A).subtype
      (fun _ _ h => Subtype.ext h) α
      (fun σ r x => endGalois_apply (geometricEndRing A).subtype
        (fun _ _ h => Subtype.ext h) (geometricEndRing_realizes A).stable σ r x)
  have : Finite α.range := end_action_finite_range α hop
  have hn : α.ker.index ≠ 0 := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  refine ⟨α.ker,hn,?_⟩
  intro σ hσ r x
  exact (endGalois_fixed_iff (geometricEndRing A).subtype
    (fun _ _ h => Subtype.ext h) (geometricEndRing_realizes A).stable σ r).mp
    (show α σ r = r by rw [show α σ = 1 from hσ]; rfl) x

end Q473Plus.Elliptic

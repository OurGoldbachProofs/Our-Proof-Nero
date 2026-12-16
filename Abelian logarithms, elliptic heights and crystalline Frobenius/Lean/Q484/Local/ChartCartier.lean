import Q484.Local.CartierIntersection
import Q484.Local.HyperplaneChart
import Q484.Local.CutRange
import Q484.Projection.Integral

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

variable {I K : Type} [Field K] {X Y : Scheme.{0}}
    (f : X ⟶ space I K) [IsClosedImmersion f] (c : I)
    (j : Y ⟶ X) [IsClosedImmersion j]

/-- Scheme-theoretic hyperplane section in every standard affine chart. -/
def HyperplaneCut : Prop :=
  ∀ i : I, ∀ b : Γ(X, f ⁻¹ᵁ U K i), j.app (f ⁻¹ᵁ U K i) b = 0 ↔ hyperplaneEq f i c ∣ b

theorem chartIndex (x : X) : ∃ i : I, x ∈ f ⁻¹ᵁ U K i := by
  apply TopologicalSpace.Opens.mem_iSup.mp
  rw [hyperplane_cover f]
  trivial

theorem hyperplane_cartier [AlgebraicGeometry.IsIntegral X]
    (hn : Nonempty (f ⁻¹ᵁ U K c)) (cut : HyperplaneCut f c j) :
    EffectiveCartierImmersion j := by
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨i,hi⟩ := chartIndex f x
  exact ⟨_,hi,hyperplane_affine f i,_,hyperplane_regular f i c ⟨⟨x,hi⟩⟩ hn,cut i⟩

theorem hyperplane_range (cut : HyperplaneCut f c j) :
    Set.range j = (↑(f ⁻¹ᵁ U K c) : Set X)ᶜ := by
  ext x
  obtain ⟨i,hi⟩ := chartIndex f x
  rw [cut_range j _ (hyperplane_affine f i) _ (cut i) x hi, hyperplane_basicOpen]
  change (¬ (x ∈ f ⁻¹ᵁ U K i ∧ x ∈ f ⁻¹ᵁ U K c)) ↔ x ∉ f ⁻¹ᵁ U K c
  simp only [hi, true_and]

theorem chartIntersection_uniform [CharZero K] [IsAlgClosed K]
    (fw : fixedIncidenceIntersectionInput K)
    (A : AbelianVariety K) {E : Over (Spec (.of K))} (e : E ⟶ A.variety)
    [IsClosedImmersion e.left] (emb : A.variety.left ⟶ space I K)
    [IsClosedImmersion emb] (hn : Nonempty (emb ⁻¹ᵁ U K c))
    (cut : HyperplaneCut emb c e.left)
    (g : ℕ) (hg : 0 < g) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N →
      ∀ {Lab Fac Tor : Type} [Fintype Tor] [DecidableEq Tor]
        (label : Fac → Tor → (fieldSource K ⟶ A.variety)),
        (∀ a, Function.Injective (label a)) → (∀ a t, label a t ^ N = 1) →
        ∀ S : Finset Lab, S.card = g+1 → ∀ a,
          (schemeLoci e label g S a).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))) := by
  letI := Q484.Projection.abelian_integral A
  exact fixedIntersection_uniform fw A e g hg hdim (hyperplane_cartier emb c e.left hn cut)

end Q484.Local

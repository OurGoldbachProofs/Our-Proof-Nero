import Q484.Local.HyperplaneChart
import Q484.Projection.ProjectiveChartRatio

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Local
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ space I K)

private theorem hyperplaneRestrict {V D : (space I K).Opens} (h : V ≤ D)
    (s : Γ(space I K, D)) {W : X.Opens} (hv : W ≤ f ⁻¹ᵁ V) :
    f.appLE V W hv ((space I K).presheaf.map (homOfLE h).op s) =
      f.appLE D W (by intro z ht; exact h (hv ht)) s :=
  ConcreteCategory.congr_hom (f.map_appLE hv (homOfLE h).op) s

theorem hyperplaneTransition (i k j : I) {W : X.Opens}
    (hi : W ≤ f ⁻¹ᵁ U K i) (hk : W ≤ f ⁻¹ᵁ U K k) :
    X.presheaf.map (homOfLE hi).op (hyperplaneEq f i j) =
      X.presheaf.map (homOfLE hi).op (hyperplaneEq f i k) *
        X.presheaf.map (homOfLE hk).op (hyperplaneEq f k j) := by
  have ho : W ≤ f ⁻¹ᵁ overlap K i k := by
    rw [overlap_eq]
    intro z hz
    exact ⟨hi hz, hk hz⟩
  have h := congrArg (fun s : Γ(space I K, overlap K i k) =>
    f.appLE (overlap K i k) W ho s) (ratio_transition K i k j)
  dsimp only at h
  rw [map_mul] at h
  unfold ratioRes at h
  rw [hyperplaneRestrict, hyperplaneRestrict, hyperplaneRestrict] at h
  exact h

theorem hyperplaneOverlap (i k j : I) {W : X.Opens}
    (hi : W ≤ f ⁻¹ᵁ U K i) (hk : W ≤ f ⁻¹ᵁ U K k) :
    ∃ u : Γ(X, W), IsUnit u ∧
      X.presheaf.map (homOfLE hi).op (hyperplaneEq f i j) =
        u * X.presheaf.map (homOfLE hk).op (hyperplaneEq f k j) := by
  refine ⟨_, ?_, hyperplaneTransition f i k j hi hk⟩
  have h := hyperplaneTransition f i k i hi hk
  have he : hyperplaneEq f i i = 1 := by
    unfold hyperplaneEq
    rw [ratio_diag, map_one, map_one]
  rw [he, map_one] at h
  exact ⟨⟨_, _, h.symm, (mul_comm _ _).trans h.symm⟩, rfl⟩

end Q484.Local

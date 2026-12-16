import Q484.Local.HyperplaneOverlap
import Q484.Local.ChartQuotient
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ space I K)

private theorem pullRestrictEq {Y : Scheme.{0}} (q : Y ⟶ X)
    {V D : X.Opens} (h : V ≤ D) (s : Γ(X, D)) {W : Y.Opens} (hv : W ≤ q ⁻¹ᵁ V) :
    q.appLE V W hv (X.presheaf.map (homOfLE h).op s) =
      q.appLE D W (by intro z ht; exact h (hv ht)) s :=
  ConcreteCategory.congr_hom (q.map_appLE hv (homOfLE h).op) s

theorem hyperplane_pull_zero (i k j : I) {Y : Scheme.{0}} (q : Y ⟶ X)
    (ht : q ⁻¹ᵁ (f ⁻¹ᵁ U K k) = ⊤)
    (hz : q.app (f ⁻¹ᵁ U K k) (hyperplaneEq f k j) = 0) :
    q.app (f ⁻¹ᵁ U K i) (hyperplaneEq f i j) = 0 := by
  have hk : q ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ q ⁻¹ᵁ (f ⁻¹ᵁ U K k) := by rw [ht]; exact le_top
  have hw : q ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ q ⁻¹ᵁ ((f ⁻¹ᵁ U K i) ⊓ (f ⁻¹ᵁ U K k)) :=
    fun _ hx => ⟨hx, hk hx⟩
  have h := congrArg (fun s : Γ(X, (f ⁻¹ᵁ U K i) ⊓ (f ⁻¹ᵁ U K k)) =>
    q.appLE _ _ hw s) (hyperplaneTransition f i k j inf_le_left inf_le_right)
  dsimp only at h
  rw [map_mul, pullRestrictEq, pullRestrictEq, pullRestrictEq] at h
  simp only [Scheme.Hom.appLE_eq_app] at h
  unfold Scheme.Hom.appLE at h
  rw [CommRingCat.comp_apply, hz, map_zero, mul_zero] at h
  exact h

theorem hyperplaneIdeal [Finite I] [IsClosedImmersion f] [QuasiSeparatedSpace X] (j : I) :
    ∃ J : X.IdealSheafData, ∀ i, J.ideal ⟨_, hyperplane_affine f i⟩ =
      Ideal.span {hyperplaneEq f i j} := by
  choose Y q hqc ht hk using fun k =>
    chartQuotient _ (hyperplane_affine f k) (hyperplaneEq f k j)
  letI : ∀ k, QuasiCompact (q k) := hqc
  refine ⟨⨅ k, (q k).ker, fun i => ?_⟩
  simp only [Scheme.IdealSheafData.ideal_iInf, iInf_apply, Scheme.Hom.ker_apply]
  apply le_antisymm
  · exact (iInf_le _ i).trans (hk i).le
  refine le_iInf fun k => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
  apply hyperplane_pull_zero f i k j (q k) (ht k)
  change hyperplaneEq f k j ∈ RingHom.ker ((q k).app (f ⁻¹ᵁ U K k)).hom
  rw [hk k]
  exact Ideal.subset_span (Set.mem_singleton _)

end Q484.Local


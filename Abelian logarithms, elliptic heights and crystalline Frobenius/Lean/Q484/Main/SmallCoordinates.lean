import Q484.Main.ProjectiveCoordinates
import Q484.Geometry.AmbientOperations
import Q484.Geometry.PullChart

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology

variable {I K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
  {A : AbelianVariety K} (f : A.variety.left ⟶ space I K)

theorem coord_near (P : A.pointsOver L) (i : I) (hi : inChart (P.toMul.left ≫ f) i)
    (k : I) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ Y : A.pointsOver L in 𝓝 P, ∃ h : inChart (Y.toMul.left ≫ f) i,
      ‖affineCoord (Y.toMul.left ≫ f) i h k - affineCoord (P.toMul.left ≫ f) i hi k‖ < δ := by
  let s := sectionEquiv K i (ratio K i k)
  let V := Metric.ball (affineCoord (P.toMul.left ≫ f) i hi k) δ
  have ho : IsOpen {Y : A.pointsOver L | ∃ h : inChart (Y.toMul.left ≫ f) i,
      affineCoord (Y.toMul.left ≫ f) i h k ∈ V} :=
    fieldPoint_isOpen (A := A.variety) (L := L) (f ⁻¹ᵁ U K i) (f.app (U K i) s) V
      Metric.isOpen_ball
  filter_upwards [ho.mem_nhds (show P ∈ _ from ⟨hi,Metric.mem_ball_self hd⟩)] with Y hY
  obtain ⟨hy,hk⟩ := hY
  exact ⟨hy,by simpa only [V, Metric.mem_ball, dist_eq_norm_sub] using hk⟩

variable [Fintype I] [IsUltrametricDist L]

theorem normalized_near (P : A.pointsOver L) (x : I → L)
    (hx : Normalized (P.toMul.left ≫ f) x) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ Y : A.pointsOver L in 𝓝 P, ∃ y : I → L,
      Normalized (Y.toMul.left ≫ f) y ∧ ∀ k, ‖y k - x k‖ ≤ δ := by
  obtain ⟨i,hi⟩ := hx.unit
  have hm := (hx.mem i).mp (by rw [hi]; exact one_ne_zero)
  have he (k : I) : affineCoord (P.toMul.left ≫ f) i hm k = x k := by
    simpa only [hi, one_mul] using (hx.chart i hm k).symm
  have hall := Filter.eventually_all.mpr (fun k => coord_near f P i hm k (min δ 1)
    (lt_min hd zero_lt_one))
  filter_upwards [hall] with Y hy
  obtain ⟨h,_⟩ := hy i
  have hdif (k : I) : ‖affineCoord (Y.toMul.left ≫ f) i h k - x k‖ < min δ 1 := by
    rw [← he]
    exact (hy k).choose_spec
  refine ⟨affineCoord (Y.toMul.left ≫ f) i h, ⟨?_,⟨i,affineCoord_self _ _ _⟩,
    affineCoord_ne _ _ _, fun j hj k => affineCoord_mul _ i j h hj k⟩,
    fun k => (hdif k).le.trans (min_le_left _ _)⟩
  intro k
  have hle := IsUltrametricDist.norm_add_le_max
    (affineCoord (Y.toMul.left ≫ f) i h k - x k) (x k)
  rw [sub_add_cancel] at hle
  exact hle.trans (max_le ((hdif k).le.trans (min_le_right _ _)) (hx.bound k))

end
end Q484.Main


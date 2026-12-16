import Q484.Main.EvalNonzero
import Q484.Projection.ProjectiveChartRatio
import Q484.Projection.RatioOpen

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1200000

variable {I K L : Type} [Field K] [NormedField L] (y : Spec (.of L) ⟶ space I K)

def inChart (j : I) : Prop := y (⊥ : PrimeSpectrum L) ∈ U K j

def affineCoord (i : I) (h : inChart y i) (j : I) : L :=
  sectionValue (U K i) (sectionEquiv K i (ratio K i j)) y h

theorem affineCoord_self (i : I) (h : inChart y i) : affineCoord y i h i = 1 := by
  unfold affineCoord
  rw [ratio_diag, map_one]
  unfold sectionValue
  rw [map_one, map_one]

theorem affineCoord_ne (i : I) (h : inChart y i) (j : I) :
    affineCoord y i h j ≠ 0 ↔ inChart y j := by
  unfold affineCoord
  rw [eval_nonzero, ratio_basicOpen]
  exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩

theorem affineCoord_mul (i j : I) (hi : inChart y i) (hj : inChart y j) (k : I) :
    affineCoord y i hi k = affineCoord y i hi j * affineCoord y j hj k := by
  have ho : y (⊥ : PrimeSpectrum L) ∈ overlap K i j := by
    rw [overlap_eq]
    exact ⟨hi, hj⟩
  have hm (a b : Γ(space I K, overlap K i j)) :
      sectionValue _ (a * b) y ho = sectionValue _ a y ho * sectionValue _ b y ho := by
    unfold sectionValue
    rw [map_mul, map_mul]
  have h := congrArg (fun s : Γ(space I K, overlap K i j) =>
    sectionValue (overlap K i j) s y ho) (ratio_transition K i j k)
  rw [hm] at h
  unfold ratioRes at h
  rw [eval_restrict, eval_restrict, eval_restrict] at h
  exact h

/-- The normalized coordinates of the given geometric point, tested on every affine chart. -/
structure Normalized (x : I → L) : Prop where
  bound : ∀ i, ‖x i‖ ≤ 1
  unit : ∃ i, x i = 1
  mem : ∀ j, x j ≠ 0 ↔ inChart y j
  chart : ∀ j (hj : inChart y j) k, x k = x j * affineCoord y j hj k

theorem normalized_exists [Fintype I] : ∃ x, Normalized y x := by
  classical
  have h : y (⊥ : PrimeSpectrum L) ∈ ⨆ i : I, U K i := by rw [cover]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun k => ‖affineCoord y i hi k‖) ⟨i,Finset.mem_univ _⟩
  have hn : 0 < ‖affineCoord y i hi j‖ := by
    have hle := hj i (Finset.mem_univ _)
    rw [affineCoord_self, norm_one] at hle
    exact zero_lt_one.trans_le hle
  have h' := (affineCoord_ne y i hi j).mp (norm_pos_iff.mp hn)
  refine ⟨affineCoord y j h', ?_, ⟨j,affineCoord_self y j h'⟩, affineCoord_ne y j h',
    fun k hk r => affineCoord_mul y j k h' hk r⟩
  intro k
  have hle := hj k (Finset.mem_univ _)
  rw [affineCoord_mul y i j hi h' k, norm_mul] at hle
  exact (mul_le_mul_iff_right₀ hn).mp (by simpa only [mul_one] using hle)

end
end Q484.Main


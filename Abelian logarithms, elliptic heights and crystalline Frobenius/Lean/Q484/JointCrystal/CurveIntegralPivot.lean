import Q484.JointCrystal.CurveValuationUnit
import Q484.Main.EvalNonzero
import Q484.Projection.ProjectiveChartRatio
import Q484.Projection.RatioOpen

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.JointCrystal.FinitePlace
open Q484.Main NumberField IsDedekindDomain
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1200000

variable {I K L : Type} [Field K] [Field L] (y : Spec (.of L) ⟶ space I K)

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

theorem integral_pivot [Fintype I] [NumberField L] (v : HeightOneSpectrum (𝓞 L))
    [v.asIdeal.IsMaximal] :
    ∃ (j : I) (h : inChart y j), ∀ k,
      ∃ z, curveFrameInclusion v.asIdeal z = affineCoord y j h k := by
  classical
  have h : y (⊥ : PrimeSpectrum L) ∈ ⨆ i : I, U K i := by rw [cover]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun k => v.valuation L (affineCoord y i hi k)) ⟨i,Finset.mem_univ _⟩
  have hn : 0 < v.valuation L (affineCoord y i hi j) := by
    have hle := hj i (Finset.mem_univ _)
    rw [affineCoord_self,map_one] at hle
    exact zero_lt_one.trans_le hle
  have h' := (affineCoord_ne y i hi j).mp (by
    intro he
    rw [he,map_zero] at hn
    exact lt_irrefl _ hn)
  refine ⟨j,h',?_⟩
  intro k
  apply curve_local_representative v
  have hle := hj k (Finset.mem_univ _)
  rw [affineCoord_mul y i j hi h' k,map_mul] at hle
  exact (mul_le_mul_iff_right₀ hn).mp (by simpa only [mul_one] using hle)

end
end Q484.JointCrystal.FinitePlace

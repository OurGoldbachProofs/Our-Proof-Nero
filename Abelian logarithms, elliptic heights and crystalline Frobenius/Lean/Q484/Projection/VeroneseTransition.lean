import Q484.Projection.VeroneseCoordinates
import Q484.Projection.ProjectiveChartRatio
import Q484.Projection.ProjectiveChartScale

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
open Q484.Projection.ProjectiveChart
namespace Q484.Projection.Veronese
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 900000
variable {ι F : Type} [Field F] {T : Scheme.{0}} (u : T ⟶ space ι F)

private theorem pull_restrict {V : (space ι F).Opens} (a : ι)
    (ha : u ⁻¹ᵁ U F a = ⊤) (h : V ≤ U F a) (hv : ⊤ ≤ u ⁻¹ᵁ V)
    (s : Γ(space ι F, U F a)) :
    u.appLE V ⊤ hv ((space ι F).presheaf.map (homOfLE h).op s) = pull u a ha s :=
  ConcreteCategory.congr_hom (u.map_appLE hv (homOfLE h).op) s

variable (i j : ι) (hi : u ⁻¹ᵁ U F i = ⊤) (hj : u ⁻¹ᵁ U F j = ⊤)

include hi hj in
private theorem overlap_top : ⊤ ≤ u ⁻¹ᵁ overlap F i j := by
  rw [overlap_eq]
  intro x hx
  exact ⟨hi.ge hx, hj.ge hx⟩

theorem coord_transition (k : ι) :
    coord u i hi j * coord u j hj k = coord u i hi k := by
  have hv := overlap_top u i j hi hj
  have h := congrArg (fun s : Γ(space ι F, overlap F i j) =>
    u.appLE (overlap F i j) ⊤ hv s) (ratio_transition F i j k)
  dsimp only at h
  rw [map_mul] at h
  unfold ratioRes at h
  rw [pull_restrict u i hi, pull_restrict u i hi, pull_restrict u j hj] at h
  exact h.symm

private theorem constant_transition (a : F) :
    homValue u i hi (C a) = homValue u j hj (C a) := by
  have hv := overlap_top u i j hi hj
  unfold homValue
  rw [specialize, eval₂Hom_C, specialize, eval₂Hom_C, chartEquiv_C, chartEquiv_C]
  rw [← pull_restrict u i hi (overlap_le F i j i j rfl) hv,
    ← pull_restrict u j hj (overlap_le F i j j i (mul_comm _ _)) hv,
    restrict_section F i j i j rfl, restrict_section F i j j i (mul_comm _ _)]
  simp only [scalar, RingHom.comp_apply, awayMap_fromZeroRingHom]

theorem homValue_transition {d : ℕ} {p : MvPolynomial ι F} (hp : p.IsHomogeneous d) :
    homValue u i hi p = coord u i hi j ^ d * homValue u j hj p := by
  rw [mul_comm]
  refine scale_homogeneous
    ((pull u i hi).comp ((chartEquiv F i).toRingHom.comp (specialize F i)))
    ((pull u j hj).comp ((chartEquiv F j).toRingHom.comp (specialize F j)))
    (coord u i hi j) (constant_transition u i j hi hj) ?_ hp
  intro k
  change homValue u i hi (X k) = homValue u j hj (X k) * coord u i hi j
  rw [homValue_X, homValue_X, mul_comm, coord_transition]

end
end Q484.Projection.Veronese

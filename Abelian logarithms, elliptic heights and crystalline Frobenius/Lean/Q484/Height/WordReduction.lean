import Q484.Height.MarkPolynomial
import Q484.Readout.OrderedTensor
import Q484.Upper.Dual

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Upper Q484.Stopping
noncomputable section

variable {I J G : Type} [Group G] [Fintype (Col I J)] [DecidableEq (Col I J)]
  {N p : ℕ} (d : ℕ) (ρ : G →* CoordinateAut (Col I J) N)

def wordRepresentation : G →* CoordinateAut (MarkWord I J d) N :=
  (orderedTensor (ZMod N) (Col I J) d).comp ρ

theorem wordRepresentation_apply (g : G) (x : MarkWord I J d → ZMod N) :
    wordRepresentation d ρ g x =
      (Matrix.of fun i j : MarkWord I J d =>
        ∏ t, LinearMap.toMatrix' (ρ g).toLinearMap (i t) (j t)).mulVec x :=
  orderedTensor_apply _ _ _ _ _

private theorem reduction_matrix {κ : Type} [Fintype κ] [DecidableEq κ]
    (h : p ∣ N) (σ : G →* CoordinateAut κ N) (g : G) :
    LinearMap.toMatrix' (reduceRepresentation h σ g).toLinearMap =
      (LinearMap.toMatrix' (σ g).toLinearMap).map (ZMod.castHom h (ZMod p)) := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change (((LinearMap.toMatrix' (σ g).toLinearMap).map
    (ZMod.castHom h (ZMod p))).mulVec (Pi.single j 1)) i = _
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Tensoring the full marked action commutes with reduction at every divisor. -/
theorem wordRepresentation_reduce (h : p ∣ N) (g : G) (x : MarkWord I J d → ZMod p) :
    reduceRepresentation h (wordRepresentation d ρ) g x =
      (Matrix.of fun i j : MarkWord I J d =>
        ∏ t, LinearMap.toMatrix' (reduceRepresentation h ρ g).toLinearMap
          (i t) (j t)).mulVec x := by
  obtain ⟨y, rfl⟩ := residueMap_surjective _ h x
  have he : reduceRepresentation h (wordRepresentation d ρ) g (residueMap _ h y) =
      residueMap _ h (wordRepresentation d ρ g y) :=
    reduceAut_apply h (wordRepresentation d ρ g) y
  rw [he, wordRepresentation_apply, residue_mulVec, reduction_matrix]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, map_prod]

end
end Q484.Height

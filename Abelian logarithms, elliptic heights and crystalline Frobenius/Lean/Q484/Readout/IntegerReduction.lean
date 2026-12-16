import Q484.Main.IntegerShear

namespace Q484.Readout
open Matrix Q484.Main

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem intTensorShear_pure (K : Type) [Field K] (k : ℕ) (w : ι → ℤ)
    (v : Letter ι → K) :
    (intTensorShear k w).map (Int.castRingHom K) *ᵥ pureCoordinates k v =
      pureCoordinates k (coordinateShear (fun j => (w j : K)) v) := by
  rw [cast_tensor_matrix]
  let A := LinearMap.toMatrix' (coordinateShear (fun j => (w j : K))).toLinearMap
  have hv : A *ᵥ v = coordinateShear (fun j => (w j : K)) v := by
    unfold A
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  rw [← hv]
  funext x
  change (∑ y : Fin k → Letter ι, (∏ i, A (x i) (y i)) * ∏ i, v (y i)) =
    ∏ i, ∑ j, A (x i) j * v j
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm

theorem intTensorShear_mod_pure (p : ℕ) [Fact p.Prime] (k : ℕ) (w : ι → ℤ)
    (v : Letter ι → ZMod p) :
    (intTensorShear k w).map (Int.castRingHom (ZMod p)) *ᵥ pureCoordinates k v =
      pureCoordinates k (coordinateShear (fun j => (w j : ZMod p)) v) :=
  intTensorShear_pure (ZMod p) k w v

theorem intTensorShear_mod_action (p : ℕ) [Fact p.Prime] (k : ℕ) (w : ι → ℤ)
    (v : Letter ι → ℤ) (x : Fin k → Letter ι) :
    (((intTensorShear k w) *ᵥ (fun y => ∏ i, v (y i))) x : ZMod p) =
      ∏ i, coordinateShear (fun j => (w j : ZMod p)) (fun j => (v j : ZMod p)) (x i) := by
  have h := congrFun (intTensorShear_mod_pure p k w (fun j => (v j : ZMod p))) x
  simpa only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_prod,
    Matrix.map_apply, Int.coe_castRingHom, pureCoordinates] using h

end Q484.Readout

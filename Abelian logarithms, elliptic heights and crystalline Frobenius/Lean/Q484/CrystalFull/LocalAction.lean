import Mathlib

namespace Q484.CrystalFull
noncomputable section
variable (F K : Type*) [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]

def localClosureMap (g : K ≃ₐ[F] K) (x : algebraicClosure ℚ K) : algebraicClosure ℚ K :=
  ⟨g x.val, (map_mem_algebraicClosure_iff (g.toAlgHom.restrictScalars ℚ)).mpr x.property⟩

def localClosureAction : MulSemiringAction (K ≃ₐ[F] K) (algebraicClosure ℚ K) where
  smul := localClosureMap F K
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_one g := Subtype.ext (map_one g)
  smul_zero g := Subtype.ext (map_zero g)
  smul_add g x y := Subtype.ext (map_add g x.val y.val)
  smul_mul g x y := Subtype.ext (map_mul g x.val y.val)

theorem localClosureContinuous [Algebra.IsIntegral F K]
    [TopologicalSpace (algebraicClosure ℚ K)] [DiscreteTopology (algebraicClosure ℚ K)] :
    letI := localClosureAction F K
    ContinuousSMul (K ≃ₐ[F] K) (algebraicClosure ℚ K) := by
  letI := localClosureAction F K
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  have eq : (MulAction.stabilizer (K ≃ₐ[F] K) x : Set (K ≃ₐ[F] K)) =
      (MulAction.stabilizer (K ≃ₐ[F] K) x.val : Set (K ≃ₐ[F] K)) := by
    ext g
    change localClosureMap F K g x = x ↔ g x.val = x.val
    exact Subtype.ext_iff
  rw [eq]
  exact stabilizer_isOpen_of_isIntegral (K := F) x.val

variable (B : ValuationSubring (algebraicClosure ℚ K))
    (stable : ∀ (g : K ≃ₐ[F] K) (x : ↥B), localClosureMap F K g x.val ∈ B)

def localRingAction : MulSemiringAction (K ≃ₐ[F] K) B where
  smul g x := ⟨localClosureMap F K g x.val,stable g x⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_one g := Subtype.ext (Subtype.ext (map_one g))
  smul_zero g := Subtype.ext (Subtype.ext (map_zero g))
  smul_add g x y := Subtype.ext (Subtype.ext (map_add g x.val.val y.val.val))
  smul_mul g x y := Subtype.ext (Subtype.ext (map_mul g x.val.val y.val.val))

theorem localRingContinuous [Algebra.IsIntegral F K] [TopologicalSpace B] [DiscreteTopology B] :
    letI := localRingAction F K B stable
    ContinuousSMul (K ≃ₐ[F] K) B := by
  letI := localRingAction F K B stable
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  have eq : (MulAction.stabilizer (K ≃ₐ[F] K) x : Set (K ≃ₐ[F] K)) =
      (MulAction.stabilizer (K ≃ₐ[F] K) x.val.val : Set (K ≃ₐ[F] K)) := by
    ext g
    change g • x = x ↔ g x.val.val = x.val.val
    exact ⟨fun h => congrArg (fun z : ↥B => z.val.val) h,
      fun h => Subtype.ext (Subtype.ext h)⟩
  rw [eq]
  exact stabilizer_isOpen_of_isIntegral (K := F) x.val.val

end
end Q484.CrystalFull

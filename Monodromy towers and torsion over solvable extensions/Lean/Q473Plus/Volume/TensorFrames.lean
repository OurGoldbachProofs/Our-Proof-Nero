import Q473Plus.Volume.CanonicalOverlaps

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    {I J : Type} (U : I → X.Opens) (V : J → X.Opens)
    [∀ i, Nonempty (U i)] [∀ j, Nonempty (V j)]

structure FrameChange (a : I → X.functionFieldˣ) (b : J → X.functionFieldˣ) where
  unit : ∀ i j, Γ(X, U i ⊓ V j)ˣ
  change : ∀ i j, ∀ h : Nonempty ((U i ⊓ V j) : X.Opens),
    (↑(a i) : X.functionField) *
      @Scheme.germToFunctionField X _ (U i ⊓ V j) h (unit i j) = ↑(b j)

namespace FrameChange
variable {X U V} {a c : I → X.functionFieldˣ} {b d : J → X.functionFieldˣ}

noncomputable def tensor (A : FrameChange X U V a b) (B : FrameChange X U V c d) :
    FrameChange X U V (fun i => a i * c i) (fun j => b j * d j) where
  unit i j := A.unit i j * B.unit i j
  change := by
    intro i j h
    simp only [Units.val_mul, map_mul]
    rw [← A.change i j h, ← B.change i j h]
    ring

noncomputable def power (A : FrameChange X U V a b) (m : ℕ) :
    FrameChange X U V (fun i => a i ^ m) (fun j => b j ^ m) where
  unit i j := A.unit i j ^ m
  change := by
    intro i j h
    simpa [mul_pow] using
      congrArg (fun z : X.functionField => z ^ m) (A.change i j h)

noncomputable def dual (A : FrameChange X U V a b) :
    FrameChange X U V (fun i => (a i)⁻¹) (fun j => (b j)⁻¹) where
  unit i j := (A.unit i j)⁻¹
  change := by
    intro i j h
    apply mul_left_cancel₀ (b j).ne_zero
    rw [Units.mul_inv, ← A.change i j h]
    rw [mul_mul_mul_comm, Units.mul_inv, ← map_mul, Units.mul_inv, map_one, one_mul]

end FrameChange
end Q473Plus.Volume.Cartier

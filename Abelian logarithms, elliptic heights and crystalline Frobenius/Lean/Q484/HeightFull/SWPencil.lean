import Q484.HeightFull.Coordinates

namespace Q484.Height
open Q484.Crystal

variable {I K L F W : Type} [Fintype I] [LinearOrder I] [Nonempty I]
    [Field K] [Field L] [Field F] [Algebra K L] [Algebra F L]
    [AddCommGroup W] [Module F W]
    [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ K] [IsScalarTower ℚ K L]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

/-- §6.5, including rank one. The scalar rule determines a unique vector
without a sign choice. Its second coordinate has the negative sign. -/
theorem sw_pencil_of_pair_grids
    (e : Module.Basis I F W) (B : LinearMap.BilinForm F W)
    (f : W →ₗ[F] F) (h : Sym2 I → F)
    (entries : ∀ i j, B (e i) (e j) = h s(i,j))
    (t : I → L) (g : PairIndex I → L) (a b : K) (ha : a ≠ 0)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    let q := fun i => algebraMap F L (f (e i))
    (∀ z : PairIndex I, algebraMap K L (a^2) * algebraMap F L (h (pairIndexEquiv I z)) =
      g z - t z.val.1 * (algebraMap K L a * q z.val.2) -
      algebraMap K L b * (algebraMap K L a * q z.val.1) * (algebraMap K L a * q z.val.2)) →
    HasMarkedGrids U (Sum.elim (fun z : I × Fin 2 =>
      if z.2 = 0 then algebraMap K L a * q z.1 else t z.1) g) →
    let M := LinearMap.BilinForm.toMatrix e B
    let v := fun i => f (e i)
    let r := fun i : Bool => if i then -dotProduct v (M.adjugate.mulVec v) else M.det
    (∀ s : Bool → F, (∀ c : F, s false - c * s true =
      (M + c • Matrix.vecMulVec v v).det) ↔ s = r) ∧
    AlgebraicIndependent K (fun i => algebraMap F L (r i)) ∧
    Transcendental K (algebraMap F L (r false / r true)) ∧
    ∀ c : F, ¬ (B + c • f.smulRight f).Nondegenerate ↔ c = r false / r true := by
  intro q formula levels M v r
  have hi := joint_of_pair_grids q t g (fun z => algebraMap F L (h z)) a b ha formula U levels
  have sw : ∀ c : F, r false - c * r true = (M + c • Matrix.vecMulVec v v).det := by
    intro c
    simp [r, pencil_det, sub_eq_add_neg]
  refine ⟨?_, regulator_coordinates_and_parameter e B f h entries hi r sw⟩
  intro s
  constructor
  · intro hs
    have h0 : s false = r false := by simpa using (hs 0).trans (sw 0).symm
    have h1 := (hs 1).trans (sw 1).symm
    rw [h0, one_mul, one_mul] at h1
    funext i
    cases i
    · exact h0
    · exact sub_right_inj.mp h1
  · rintro rfl
    exact sw

end Q484.Height

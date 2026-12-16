import Q484.Crystal.Frame
import Q484.Crystal.TensorLift
import Q484.Criterion.Adjugate

namespace Q484.JointCrystal
open Matrix Q484.Crystal Q484.Criterion
noncomputable section

variable {ι κ K : Type} [Field K]
abbrev Cross (ι κ K : Type) [Field K] := ((ι × Fin 2) → K) →ₗ[K] (κ → K)

def logPart (x : Col ι κ → K) (ia : ι × Fin 2) := x (.log ia.1 ia.2)

def jetDirection (ι κ K : Type) [Field K] : Col ι κ → K
  | .scalar => 1
  | .log _ _ => 0
  | .center _ => 0
  | .moving a b => (1 : Matrix (Fin 2) (Fin 2) K) a b
  | .fixed a b => (1 : Matrix (Fin 2) (Fin 2) K) a b

def jetMap (B : Matrix (Fin 2) (Fin 2) K) (m : MarkIndex ι κ → K)
    (c : Cross ι κ K) : (Col ι κ → K) →ₗ[K] (Col ι κ → K) where
  toFun x := fun
    | .scalar => x .scalar
    | .log i a => (B *ᵥ (fun b => x (.log i b) + x .scalar * m (.inl (i,b)))) a
    | .center j => x (.center j) + c (logPart x) j + x .scalar * m (.inr j)
    | .moving a b => (B *ᵥ (fun i => x (.moving i b))) a
    | .fixed a b => x (.fixed a b)
  map_add' x y := by
    have he : logPart (x + y) = logPart x + logPart y := rfl
    funext s
    cases s <;> simp [he, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  map_smul' t x := by
    have he : logPart (t • x) = t • logPart x := rfl
    funext s
    cases s <;> simp [he, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

def periodMap (U : Matrix (Fin 2) (Fin 2) K) :
    (Col ι κ → K) →ₗ[K] (Col ι κ → K) where
  toFun x := fun
    | .scalar => U.det * x .scalar
    | .log i a => (U *ᵥ (fun b => x (.log i b))) a
    | .center j => x (.center j)
    | .moving a b => (U *ᵥ (fun i => x (.moving i b))) a
    | .fixed a b => (U *ᵥ (fun i => x (.fixed i b))) a
  map_add' x y := by
    funext s
    cases s <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  map_smul' t x := by
    funext s
    cases s <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

variable [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]

def jetMatrix (B : Matrix (Fin 2) (Fin 2) K) (m : MarkIndex ι κ → K)
    (c : Cross ι κ K) := LinearMap.toMatrix' (jetMap B m c)

def periodMatrix (U : Matrix (Fin 2) (Fin 2) K) : Matrix (Col ι κ) (Col ι κ) K :=
  LinearMap.toMatrix' (periodMap U)

theorem jetDirection_image (U B : Matrix (Fin 2) (Fin 2) K)
    (m : MarkIndex ι κ → K) (c : Cross ι κ K) :
    periodMatrix U *ᵥ (jetMatrix B m c *ᵥ jetDirection ι κ K) = rawFrame U B m := by
  unfold periodMatrix jetMatrix
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  have he : logPart (jetDirection ι κ K) = 0 := rfl
  funext s
  cases s <;> simp [periodMap, jetMap, he, jetDirection, rawFrame, Matrix.mulVec,
    Matrix.mul_apply, Matrix.one_apply, dotProduct, Fin.sum_univ_two] <;>
    try ring1
  all_goals rename_i a b; fin_cases b <;> simp

theorem jet_sample_transport (k : ℕ) (U B A : Matrix (Fin 2) (Fin 2) ℂ)
    (m n : MarkIndex ι κ → ℂ) (c d : Cross ι κ ℂ) (f g : ℂ) :
    tensorCLM k (periodMatrix U * jetMatrix B m c)
      (polyH k (tensorPower k) (jetMatrix B m c) (jetMatrix A n d)
        (jetDirection ι κ ℂ) f g) =
      (jetMatrix B m c).det ^ k • (tensorPower k (rawFrame U B m) -
        (f / g) • tensorPower k (rawFrame U A n)) := by
  have h := polyH_transformed k (tensorPower k) (periodMatrix U)
    (jetMatrix B m c) (jetMatrix A n d) (jetDirection ι κ ℂ) f g
    (tensorCLM k (periodMatrix U * jetMatrix B m c)).toLinearMap
    (by intros; funext w; simp [tensorPower, Finset.prod_mul_distrib])
    (by intro x; change tensorOp k _ (tensorPower k x) = _
        rw [tensorOp_power, Matrix.mulVec_mulVec])
  rw [jetDirection_image, jetDirection_image] at h
  exact h

end
end Q484.JointCrystal

import Q484.JointCrystal.JetSample

namespace Q484.JointCrystal
open Matrix Q484.Crystal
noncomputable section
variable {ι κ K : Type} [Field K] [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]

private theorem diag_vec {I : Type} [Fintype I] [DecidableEq I] (p x : I → K) :
    diagonal p *ᵥ x = fun i => p i * x i := by
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

private theorem det_shear {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I K) (p : I → K)
    (h₁ : ∀ x, (diagonal p) *ᵥ (M *ᵥ x - x) = M *ᵥ x - x)
    (h₂ : ∀ x, M *ᵥ (diagonal p *ᵥ x) = diagonal p *ᵥ x) : M.det = 1 := by
  have a : diagonal p * (M - 1) = M - 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact h₁ _
  have b : (M - 1) * diagonal p = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, h₂, sub_self,
      Matrix.zero_mulVec]
  simpa [a,b] using Matrix.det_one_add_mul_comm (diagonal p) (M - 1)

private def coord (a : Fin 2) : Col ι κ → K
  | .log _ i => if i = a then 1 else 0
  | .moving i _ => if i = a then 1 else 0
  | _ => 0

def pureJet (ι κ : Type) [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    (B : Matrix (Fin 2) (Fin 2) K) := jetMatrix (ι := ι) (κ := κ) B 0 0

theorem pureJet_mul (B A : Matrix (Fin 2) (Fin 2) K) :
    pureJet ι κ (B * A) = pureJet ι κ B * pureJet ι κ A := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  simp only [pureJet, jetMatrix, LinearMap.toMatrix'_mulVec]
  funext s
  cases s <;> simp [jetMap, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] <;> ring

private theorem upperDet (t : K) : (pureJet ι κ (upperShear t)).det = 1 := by
  apply det_shear _ (coord 0)
  all_goals
    intro x
    simp only [pureJet, jetMatrix, LinearMap.toMatrix'_mulVec, diag_vec]
    funext s
    cases s with
    | log i a | moving a i =>
      fin_cases a <;> simp [jetMap, upperShear, 
        coord, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | _ => simp [jetMap, coord]

private theorem lowerDet (t : K) : (pureJet ι κ (lowerShear t)).det = 1 := by
  apply det_shear _ (coord 1)
  all_goals
    intro x
    simp only [pureJet, jetMatrix, LinearMap.toMatrix'_mulVec, diag_vec]
    funext s
    cases s with
    | log i a | moving a i =>
      fin_cases a <;> simp [jetMap, lowerShear, 
        coord, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | _ => simp [jetMap, coord]

theorem pureJet_det (B : Matrix (Fin 2) (Fin 2) K) (hB : B.det = 1) :
    (pureJet ι κ B).det = 1 := by
  obtain ⟨z,rfl⟩ := fiveShears_surj B hB
  simp only [fiveShears, pureJet_mul, Matrix.det_mul, upperDet, lowerDet, one_mul]

private def centerMask : Col ι κ → K
  | .center _ => 1
  | _ => 0

private def markMask : Col ι κ → K
  | .center _ | .log _ _ => 1
  | _ => 0

private theorem crossDet (c : Cross ι κ K) : (jetMatrix 1 0 c).det = 1 := by
  apply det_shear _ centerMask
  · intro x
    simp only [jetMatrix, LinearMap.toMatrix'_mulVec, diag_vec]
    funext s
    cases s <;> simp [jetMap, centerMask]
  · intro x
    simp only [jetMatrix, LinearMap.toMatrix'_mulVec, diag_vec]
    have he : logPart (fun i : Col ι κ => centerMask i * x i) = 0 := by
      funext i
      simp [logPart, centerMask]
    funext s
    cases s <;> simp [jetMap, he]

private theorem marksDet (m : MarkIndex ι κ → K) : (jetMatrix 1 m 0).det = 1 := by
  apply det_shear _ markMask
  all_goals
    intro x
    simp only [jetMatrix, LinearMap.toMatrix'_mulVec, diag_vec]
    funext s
    cases s <;> simp [jetMap, markMask]

theorem jetMatrix_det (B : Matrix (Fin 2) (Fin 2) K) (m : MarkIndex ι κ → K)
    (c : Cross ι κ K) (hB : B.det = 1) : (jetMatrix B m c).det = 1 := by
  have he : jetMatrix B m c = pureJet ι κ B * (jetMatrix 1 m 0 * jetMatrix 1 0 c) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [pureJet, jetMatrix, LinearMap.toMatrix'_mulVec]
    funext s
    cases s <;> simp [jetMap]
  rw [he, Matrix.det_mul, Matrix.det_mul, pureJet_det B hB, marksDet, crossDet,
    one_mul, one_mul]

end
end Q484.JointCrystal

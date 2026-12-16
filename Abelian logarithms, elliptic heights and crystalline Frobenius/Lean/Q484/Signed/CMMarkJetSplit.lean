import Q484.Signed.CMMarkConvolution

namespace Q484.Signed
variable {d : ℕ} {K : Type} [Field K]

theorem cmJetMatrix_split (S : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → K) :
    cmJetMatrix S a = a 0 • (1 : Matrix ↥S ↥S K) +
      cmJetMatrix S (fun t => if t = 0 then 0 else a t) := by
  rw [← cmJetMatrix_one, ← cmJetMatrix_smul, ← cmJetMatrix_add]
  apply congrArg (cmJetMatrix S)
  funext t
  by_cases h : t = 0 <;> simp [h]

theorem cmJetMatrix_inv (S : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → K)
    (b : Matrix ↥S ↥S K) (h : cmJetMatrix S a * b = 1) :
    (cmJetMatrix S a)⁻¹ = b :=
  Matrix.inv_eq_right_inv h

end Q484.Signed

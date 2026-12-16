import Q484.MovingCompare.RoundRealized

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {s d A ρ : ℕ} {I H G S : Type} [Fintype I] [Fintype H]
    [DecidableEq I] [DecidableEq H]

def signLabel {J : Type} (label : J → (Fin s → Fin 2) → ℕ → S)
    (i : J × Bool) (w : Fin s → Fin 2) (j : ℕ) : S × Bool := (label i.1 w j, i.2)

def signMatrix {J α β : Type} (M : J → Matrix α β ℂ) (i : J × Bool) :
    Matrix α β ℂ := (M i.1).map (roundSign i.2)

def signBlocks (c : S → Fin A → Matrix H H ℂ) (z : S × Bool) (j : Fin A) :
    Matrix H H ℂ := (c z.1 j).map (roundSign z.2)

theorem roundSign_norm (b : Bool) (z : ℂ) : ‖roundSign b z‖ = ‖z‖ := by
  cases b
  · exact norm_star z
  · rfl

theorem signMatrix_bound {J α β : Type} (M : J → Matrix α β ℂ) {R : ℝ}
    (h : ∀ i u v, ‖M i u v‖ ≤ R) (i : J × Bool) (u : α) (v : β) :
    ‖signMatrix M i u v‖ ≤ R := by
  rw [signMatrix, Matrix.map_apply, roundSign_norm]
  exact h i.1 u v

theorem signLabel_bit {J : Type} (label : J → (Fin s → Fin 2) → ℕ → S)
    (bit : ∀ i (j : Fin s) (w w' : Fin s → Fin 2), w j = w' j →
      label i w j.val = label i w' j.val)
    (i : J × Bool) (j : Fin s) (w w' : Fin s → Fin 2) (h : w j = w' j) :
    signLabel label i w j.val = signLabel label i w' j.val := by
  unfold signLabel
  rw [bit i.1 j w w' h]

omit [DecidableEq H] in
theorem roundSign_assigned
    (c : S → Fin A → Matrix H H ℂ)
    (P : S → Matrix (RoundState A I H) (Fin ρ) ℂ)
    (Q : S → Matrix (Fin ρ) (RoundState A I H) ℂ) (z : S × Bool) :
    (assignedBlocks (repeatedInput I (c z.1)) + P z.1 * Q z.1).map (roundSign z.2) =
      assignedBlocks (repeatedInput I (signBlocks c z)) + signMatrix P z * signMatrix Q z := by
  have e : (assignedBlocks (repeatedInput I (c z.1))).map (roundSign z.2) =
      assignedBlocks (repeatedInput I (signBlocks c z)) := by
    ext u v
    by_cases h : u.1 = v.1 <;> by_cases h' : u.2.1 = v.2.1 <;>
      simp [assignedBlocks, repeatedInput, Matrix.kronecker, Matrix.kroneckerMap,
        Matrix.one_apply, signBlocks, h, h']
  unfold signMatrix
  rw [← e, ← roundSign_mul]
  ext u v
  simp only [Matrix.map_apply, Matrix.add_apply, map_add]

theorem roundSigns (model : G → Entry s d → ℂ) (bad : Finset G) (k : ℕ)
    (label : ↥bad → (Fin s → Fin 2) → ℕ → S)
    (c : S → Fin A → Matrix H H ℂ)
    (P : S → Matrix (RoundState A I H) (Fin ρ) ℂ)
    (Q : S → Matrix (Fin ρ) (RoundState A I H) ℂ)
    (X : ↥bad → Matrix (EndIndex s d) (RoundState A I H) ℂ)
    (Y : ↥bad → Matrix (RoundState A I H) (EndIndex s d) ℂ)
    (hc : ∀ z i u v, ‖c z i u v‖ ≤ 2^k)
    (hP : ∀ z u i, ‖P z u i‖ ≤ 2^k) (hQ : ∀ z i v, ‖Q z i v‖ ≤ 2^k)
    (hX : ∀ i j u, ‖X i j u‖ ≤ 2^k) (hY : ∀ i u j, ‖Y i u j‖ ≤ 2^k)
    (hF : ∀ z u v, ‖(assignedBlocks (repeatedInput I (c z)) + P z * Q z) u v‖ ≤ 2^k)
    (hT : ∀ i : ↥bad, model i.val =
      roundChain (fun w j => assignedBlocks (repeatedInput I (c (label i w j))) +
        P (label i w j) * Q (label i w j)) (X i) (Y i))
    (bit : ∀ i (j : Fin s) (w w' : Fin s → Fin 2), w j = w' j →
      label i w j.val = label i w' j.val) :
    (∀ z i u v, ‖signBlocks c z i u v‖ ≤ 2^k) ∧
    (∀ z u i, ‖signMatrix P z u i‖ ≤ 2^k) ∧ (∀ z i v, ‖signMatrix Q z i v‖ ≤ 2^k) ∧
    (∀ i j u, ‖signMatrix X i j u‖ ≤ 2^k) ∧ (∀ i u j, ‖signMatrix Y i u j‖ ≤ 2^k) ∧
    (∀ z u v, ‖(assignedBlocks (repeatedInput I (signBlocks c z)) +
      signMatrix P z * signMatrix Q z) u v‖ ≤ 2^k) ∧
    (∀ i, signedArrays model bad i =
      roundChain (fun w j => assignedBlocks (repeatedInput I (signBlocks c (signLabel label i w j))) +
        signMatrix P (signLabel label i w j) * signMatrix Q (signLabel label i w j))
        (signMatrix X i) (signMatrix Y i)) ∧
    (∀ i (j : Fin s) (w w' : Fin s → Fin 2), w j = w' j →
      signLabel label i w j.val = signLabel label i w' j.val) := by
  refine ⟨?_, signMatrix_bound P hP, signMatrix_bound Q hQ,
    signMatrix_bound X hX, signMatrix_bound Y hY, ?_, ?_, signLabel_bit label bit⟩
  · intro z i u v
    rw [signBlocks, Matrix.map_apply, roundSign_norm]
    exact hc z.1 i u v
  · intro z u v
    rw [← roundSign_assigned, Matrix.map_apply, roundSign_norm]
    exact hF z.1 u v
  · intro i
    have he := signed_roundChain model bad
      (fun g w j => assignedBlocks (repeatedInput I (c (label g w j))) +
        P (label g w j) * Q (label g w j)) X Y hT i
    rw [he]
    have eq (w : Fin s → Fin 2) (j : ℕ) := roundSign_assigned c P Q (signLabel label i w j)
    exact congrArg (fun M => roundChain M (signMatrix X i) (signMatrix Y i))
      (funext fun w => funext fun j => eq w j)

end
end Q484.MovingCompare

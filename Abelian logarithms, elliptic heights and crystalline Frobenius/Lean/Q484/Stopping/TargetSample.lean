import Q484.Stopping.TargetCharacter
import Q484.Stopping.TargetPeriod
import Q484.Readout.JetSample
import Q484.Smooth.GlobalCosetDirection

namespace Q484.Stopping
open Q484.Readout Q484.Main Q484.Smooth Matrix
noncomputable section

variable {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)

def targetBlock : Unit ⊕ (Option (Fin n) × Fin n) ≃ Letter (Fin n) where
  toFun
    | .inl x => .inl x
    | .inr (none,i) => .inr (.inl i)
    | .inr (some j,i) => .inr (.inr (i,j))
  invFun
    | .inl x => .inl x
    | .inr (.inl i) => .inr (none,i)
    | .inr (.inr (i,j)) => .inr (some j,i)
  left_inv := by rintro (x | ⟨_ | j,i⟩) <;> rfl
  right_inv := by rintro (x | i | ⟨i,j⟩) <;> rfl

def targetLetter : Fin d ≃ Letter (Fin n) := h.trans targetBlock

def targetWord (k : ℕ) (e : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) :
    (Fin k → Fin d) ≃ (Fin k → Letter (Fin n)) :=
  Equiv.arrowCongr (Equiv.refl _) (targetLetter e)

set_option maxHeartbeats 1800000 in
theorem target_vector (w : Fin d) :
    ((shiftBasisMatrix h period t mark)ᵀ *ᵥ (jetDirection (Fin n) ℂ ∘ targetLetter h)) w =
    periodVector (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I))
      (t mark) (targetLetter h w) := by
  rw [target_character]
  let U := scaledPeriod period t (2*Real.pi*Complex.I)
  let z := jetDirection (Fin n) ℂ ∘ targetLetter h
  have hz : z (h.symm (.inl ())) = 1 := by
    change jetDirection (Fin n) ℂ (targetBlock (h (h.symm (.inl ())))) = 1
    rw [h.apply_symm_apply]
    rfl
  have hnone : (fun i => z (Q484.Readout.shiftBlock h none i)) = 0 := by
    funext i
    change jetDirection (Fin n) ℂ (targetBlock (h (h.symm (.inr (none,i))))) = _
    rw [h.apply_symm_apply]
    rfl
  have hsome (j : Fin n) : (fun i => z (Q484.Readout.shiftBlock h (some j) i)) =
      (1 : Matrix (Fin n) (Fin n) ℂ).col j := by
    funext i
    change jetDirection (Fin n) ℂ (targetBlock (h (h.symm (.inr (some j,i))))) = _
    rw [h.apply_symm_apply]
    rfl
  change -z (h.symm (.inl ())) * shiftBasisDelta h period t mark w +
    (∑ j, shiftBasisForm h period t w j (fun i => z (Q484.Readout.shiftBlock h j i))) = _
  rw [hz,Fintype.sum_option,hnone,map_zero,zero_add]
  have he (j : Fin n) :
      shiftBasisForm h period t w (some j) (fun i => z (Q484.Readout.shiftBlock h (some j) i)) =
        ∑ l, (shiftBaseFreq h w (some j) l : ℂ) * U l j := by
    rw [hsome,target_period]
    have hc : U *ᵥ (1 : Matrix (Fin n) (Fin n) ℂ).col j = U.col j := by
      change (U * (1 : Matrix (Fin n) (Fin n) ℂ)).col j = _
      rw [Matrix.mul_one]
    change (∑ l, (shiftBaseFreq h w (some j) l : ℂ) * (U *ᵥ (1 : Matrix (Fin n) (Fin n) ℂ).col j) l) = _
    rw [hc]
    rfl
  have hd : shiftBasisDelta h period t mark w =
      (∑ l, (shiftBaseFreq h w none l : ℂ) * (U *ᵥ t mark) l) -
      2*Real.pi*Complex.I * (shiftBaseMark h w : ℂ) := by
    unfold shiftBasisDelta periodDelta
    dsimp only [U]
    rw [← target_period]
    rfl
  simp only [he,hd]
  rcases hw : h w with (_ | ⟨_ | j,i⟩) <;>
    simp [targetLetter,targetBlock,hw,periodVector,shiftBaseMark,shiftBaseFreq,U]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

theorem target_sample (k : ℕ) (g : Fin k → Fin d) :
    globalFullTransform (fun _ : Fin k => shiftBasisMatrix h period t mark)
      (pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter h)) g =
    sample k (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I))
      (t mark) (targetWord k h g) := by
  exact (globalFullTransform_pure (fun _ : Fin k => shiftBasisMatrix h period t mark)
    (fun _ => jetDirection (Fin n) ℂ ∘ targetLetter h) g).trans
      (Finset.prod_congr rfl fun i _ => target_vector h period t mark (g i))

end
end Q484.Stopping




import Q484.Stopping.TargetSample
import Q484.Readout.JetOrbit

namespace Q484.Readout
open Q484.Main Q484.Stopping Matrix

set_option maxHeartbeats 2800000 in
theorem nodeTargetVector {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (z : Fin n → ℂ) (x : Letter (Fin n) → ℂ) (w : Fin d) :
    ((shiftBasisMatrix h period t (t.symm z))ᵀ *ᵥ (x ∘ targetLetter h)) w =
      ((periodDiagonal (2 * Real.pi * Complex.I) (scaledPeriod period t (2 * Real.pi * Complex.I)) *
        jetMatrix z) *ᵥ x) (targetLetter h w) := by
  obtain ⟨⟨a,v,S⟩,rfl⟩ := (blockColumns (ι := Fin n) (K := ℂ)).surjective x
  let U := scaledPeriod period t (2 * Real.pi * Complex.I)
  let y := blockColumns (a,v,S) ∘ targetLetter h
  have ha : y (h.symm (.inl ())) = a := by
    change blockColumns (a,v,S) (targetBlock (h (h.symm (.inl ())))) = a
    rw [h.apply_symm_apply]
    rfl
  have hv : (fun i => y (shiftBlock h none i)) = v := by
    funext i
    change blockColumns (a,v,S) (targetBlock (h (h.symm (.inr (none,i))))) = _
    rw [h.apply_symm_apply]
    rfl
  have hs (j : Fin n) : (fun i => y (shiftBlock h (some j) i)) = S j := by
    funext i
    change blockColumns (a,v,S) (targetBlock (h (h.symm (.inr (some j,i))))) = _
    rw [h.apply_symm_apply]
    rfl
  have hd : shiftBasisDelta h period t (t.symm z) w =
      (∑ l, (shiftBaseFreq h w none l : ℂ) * (U *ᵥ z) l) -
        2 * Real.pi * Complex.I * (shiftBaseMark h w : ℂ) := by
    unfold shiftBasisDelta periodDelta
    rw [t.apply_symm_apply]
    exact congrArg (fun a => a - 2 * Real.pi * Complex.I * (shiftBaseMark h w : ℂ))
      (target_period h period t w none z)
  rw [target_character, ← Matrix.mulVec_mulVec, jetMatrix, LinearMap.toMatrix'_mulVec,
    LinearEquiv.coe_coe, ← blockColumns_jetShear]
  change -y (h.symm (.inl ())) * shiftBasisDelta h period t (t.symm z) w +
    (∑ j, shiftBasisForm h period t w j (fun i => y (shiftBlock h j i))) =
    (periodDiagonal (2 * Real.pi * Complex.I) U *ᵥ blockColumns (a,v - a • z,S)) (targetLetter h w)
  rw [ha,hd,Fintype.sum_option,hv,periodDiagonal_apply,Matrix.mulVec_sub,Matrix.mulVec_smul]
  simp only [hs, target_period]
  have h0 (b : ℂ) (u : Fin n → ℂ) (M : Fin n → Fin n → ℂ) (r : Unit) :
      blockColumns (b,u,M) (.inl r) = b := rfl
  have h1 (b : ℂ) (u : Fin n → ℂ) (M : Fin n → Fin n → ℂ) (i : Fin n) :
      blockColumns (b,u,M) (.inr (.inl i)) = u i := rfl
  have h2 (b : ℂ) (u : Fin n → ℂ) (M : Fin n → Fin n → ℂ) (i j : Fin n) :
      blockColumns (b,u,M) (.inr (.inr (i,j))) = M j i := rfl
  rcases hw : h w with (_ | ⟨_ | j,i⟩) <;>
    simp [targetLetter,targetBlock,hw,shiftBaseMark,shiftBaseFreq,U,h0,h1,h2,Pi.smul_apply,smul_eq_mul]
  · ring
  · ring
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp

end Q484.Readout

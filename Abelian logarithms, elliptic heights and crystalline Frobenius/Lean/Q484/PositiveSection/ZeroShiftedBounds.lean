import Q484.Arch.ShiftedJet
import Q484.Local.CoefficientHeight
namespace Q484.PositiveSection
open Q484.Local Q484.Arch NumberField MvPolynomial

theorem zeroShiftedBounds {F I D U V : Type} [Field F] [NumberField F] [DecidableEq I]
    {l : ℕ} (S : Finset (Fin l → ℕ)) (idx : D × I ≃ I × ↥S)
    (hidx : ∀ k i, (idx (k,i)).1 = i)
    (jet : U → I → (Fin l → ℕ) → MvPolynomial V F)
    (Hrow : ℝ) (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (good : FinitePlace F → I → Prop) (arch : InfinitePlace F → I → Prop)
    (degree : ℕ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u j m, (jet u i j).coeff m = z) Hrow)
    (hf : ∀ v i, good v i → ∀ z, (∃ u j m, (jet u i j).coeff m = z) → v z ≤ (2:ℝ)^b v)
    (ha : ∀ w i, arch w i → ∀ z, (∃ u j m, (jet u i j).coeff m = z) →
      ‖w.embedding z‖ ≤ (2:ℝ)^a w)
    (hd : ∀ u i j, (jet u i j).totalDegree ≤ degree) :
    let raw := fun u => shiftedJet S idx 1 (jet u)
    (∀ i, jointEnvelope (K := F) (fun z => ∃ u k r m, (raw u (k,i) (r,i)).coeff m = z) Hrow) ∧
    (∀ u (i j : D × I), i.2 ≠ j.2 → raw u i j = 0) ∧
    (∀ (v : FinitePlace F) u m i, good v i → ∀ k r, v ((raw u (k,i) (r,i)).coeff m) ≤ (2:ℝ)^b v) ∧
    (∀ (w : InfinitePlace F) u m i, arch w i → ∀ k r,
      ‖w.embedding ((raw u (k,i) (r,i)).coeff m)‖ ≤ (2:ℝ)^a w) ∧
    ∀ u i j, (raw u i j).totalDegree ≤ degree := by
  intro raw
  have mem (u : U) (i : I) (k r : D) (m : V →₀ ℕ) :
      (raw u (k,i) (r,i)).coeff m = 0 ∨
        ∃ t j s, (jet t i j).coeff s = (raw u (k,i) (r,i)).coeff m := by
    simp only [raw,shiftedJet,Matrix.of_apply,hidx]
    split
    · exact Or.inr ⟨u,_,m,rfl⟩
    · left; simp
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨f,g,h₁,h₂,h₃,h₄,h₅⟩ := hrow i
    refine ⟨f,g,h₁,h₂,?_,?_,h₅⟩
    · rintro v _ ⟨u,k,r,m,rfl⟩
      rcases mem u i k r m with h|h
      · rw [h,map_zero]; exact (Real.exp_pos _).le
      · exact h₃ v _ h
    · rintro w _ ⟨u,k,r,m,rfl⟩
      rcases mem u i k r m with h|h
      · rw [h,map_zero,norm_zero]; exact (Real.exp_pos _).le
      · exact h₄ w _ h
  · rintro u ⟨k,i⟩ ⟨r,j⟩ hij
    change i ≠ j at hij
    simp [raw,shiftedJet,hidx,hij]
  · intro v u m i hi k r
    rcases mem u i k r m with h|h
    · rw [h,map_zero]; positivity
    · exact hf v i hi _ h
  · intro w u m i hi k r
    rcases mem u i k r m with h|h
    · rw [h,map_zero,norm_zero]; positivity
    · exact ha w i hi _ h
  · intro u i j
    simp only [raw,shiftedJet,Matrix.of_apply]
    split
    · exact hd _ _ _
    · simp

#print axioms zeroShiftedBounds
end Q484.PositiveSection

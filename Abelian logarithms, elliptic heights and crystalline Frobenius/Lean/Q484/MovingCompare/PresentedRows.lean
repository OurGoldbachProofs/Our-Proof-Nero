import Q484.Readout.RowOrbitLetter
import Q484.MovingCompare.SynchronousLetters
namespace Q484.MovingCompare
open Q484.Readout Q484.Arch Q484.Local

theorem presented_rows {σ F I S : Type} [Field F] [NumberField F] [DecidableEq I]
    {d : ℕ} (J : Finset (Fin d → ℕ)) (ii : F) (bits D : ℕ)
    (rad : I → (F →+* ℂ) → ℝ)
    (chart : I → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ)
    (raw : S → Matrix (I × ↥J) (I × ↥J) F) (H : ℝ)
    (hp : ∀ u, jetPresentation J (Equiv.refl _) 1 ii bits D rad chart (raw u))
    (h : ∀ i, jointEnvelope (K := F) (fun z => ∃ u x y, x.1 = i ∧ raw u x y = z) H) :
    (∀ i, jointEnvelope (K := F) (fun z => ∃ u k r, raw u (i,k) (i,r) = z) H) ∧
    (∀ u (i j : I × ↥J), i.1 ≠ j.1 → raw u i j = 0) := by
  constructor
  · intro i
    obtain ⟨f,a,hf,ha,fin,arch,cost⟩ := h i
    refine ⟨f,a,hf,ha,?_,?_,cost⟩
    · rintro l _ ⟨u,k,r,rfl⟩
      exact fin l _ ⟨u,(i,k),(i,r),rfl,rfl⟩
    · rintro l _ ⟨u,k,r,rfl⟩
      exact arch l _ ⟨u,(i,k),(i,r),rfl,rfl⟩
  · intro u i j hij
    obtain ⟨a,q,he,_⟩ := hp u
    rw [he]
    simp [shiftedJet,hij]

end Q484.MovingCompare

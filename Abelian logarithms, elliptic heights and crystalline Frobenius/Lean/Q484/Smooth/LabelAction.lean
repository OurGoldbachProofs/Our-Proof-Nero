import Q484.Smooth.PhaseAction
import Q484.Smooth.OrbitProduct

namespace Q484.Smooth
open Q484.Compression

variable {σ Λ : Type*} [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
  (full : Finset σ) (m J : ℕ) {n : ℕ}

noncomputable def labelAction (z : (↥full → Λ) → ℂ × (σ → ℂ)) :=
  Matrix.blockDiagonal fun l => phaseAction full m J (z l)

theorem labelAction_zero :
    labelAction full m J (0 : (↥full → Λ) → ℂ × (σ → ℂ)) = 1 := by
  simp only [labelAction, Pi.zero_apply, phaseAction_zero]
  exact Matrix.blockDiagonal_one

theorem labelAction_add (z w : (↥full → Λ) → ℂ × (σ → ℂ)) :
    labelAction full m J (z+w) = labelAction full m J z * labelAction full m J w := by
  simp only [labelAction, Pi.add_apply, phaseAction_add]
  exact Matrix.blockDiagonal_mul _ _

noncomputable def labelDirection (a : ↥full → Λ → (Fin n → ℤ) →+ ℂ)
    (b : ↥full → (Fin n → ℤ) →+ ℂ) (x : Fin n → ℤ) (l : ↥full → Λ) :
    ℂ × (σ → ℂ) :=
  (∑ r, a r (l r) (-x), fun i => if h : i ∈ full then b ⟨i,h⟩ (-x) else 0)

theorem labelDirection_single (a : ↥full → Λ → (Fin n → ℤ) →+ ℂ)
    (b : ↥full → (Fin n → ℤ) →+ ℂ) (p : Fin n) (u : ℤ) :
    (u : ℂ) • labelDirection full a b (Pi.single p 1) =
      labelDirection full a b (Pi.single p u) := by
  have eq : u • (Pi.single p 1 : Fin n → ℤ) = Pi.single p u := by
    funext r
    by_cases he : r = p
    · subst r
      simp
    · simp [Pi.single_eq_of_ne he]
  rw [← eq]
  funext l
  apply Prod.ext
  · simp only [Pi.smul_apply, Prod.smul_fst, labelDirection, ← smul_neg,
      map_zsmul, Finset.smul_sum]
    simp only [smul_eq_mul,zsmul_eq_mul]
  · funext i
    by_cases hi : i ∈ full <;>
      simp only [Pi.smul_apply, Prod.smul_snd, labelDirection, hi, ↓reduceDIte,
        ← smul_neg,map_zsmul,smul_zero] <;>
      simp only [smul_eq_mul,zsmul_eq_mul]

end Q484.Smooth

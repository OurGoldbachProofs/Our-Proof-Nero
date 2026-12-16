import Q484.Smooth.OrbitEntry
import Q484.Smooth.OrbitEquiv
import Q484.Smooth.LabelAction
import Q484.Smooth.PhasePoint

namespace Q484.Smooth
open Q484.Compression
open scoped Kronecker

variable {σ Λ : Type*} [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
  (full : Finset σ) (m J : ℕ) {n : ℕ}

set_option maxHeartbeats 1400000 in
theorem labelOrbit (a : ↥full → Λ → (Fin n → ℤ) →+ ℂ)
    (b : ↥full → (Fin n → ℤ) →+ ℂ) (x : Fin n → ℤ) :
    labelAction full m J (labelDirection full a b x) =
      ((1 : Matrix (JetIndex (fullᶜ).card J) (JetIndex (fullᶜ).card J) ℂ) ⊗ₖ
        prodOrbit m a b x).submatrix (orbitEquiv full m J Λ) (orbitEquiv full m J Λ) := by
  ext ⟨i,l⟩ ⟨j,h⟩ : 1
  let A := retainedBoxEquiv full m J i
  let B := retainedBoxEquiv full m J j
  change (if l = h then phaseAction full m J (labelDirection full a b x l) i j else 0) =
    (1 : Matrix (JetIndex (fullᶜ).card J) (JetIndex (fullᶜ).card J) ℂ) A.2 B.2 *
    prodOrbit m a b x (fun r => (A.1 r,l r)) (fun r => (B.1 r,h r))
  rw [Matrix.one_apply, prodOrbit_entry]
  by_cases hl : l = h
  · subst h
    simp only [ite_true]
    let v := fun i => if h : i ∈ full then b ⟨i,h⟩ (-x) else 0
    have hv : ∀ i ∉ full, v i = 0 := fun i hi => dif_neg hi
    have he := phasePoint full m J (∑ r, a r (l r) (-x)) v hv i j
    have hfull (r : ↥full) : v r.val = b r (-x) := dif_pos r.property
    simp only [hfull] at he
    exact he.trans (mul_comm _ _)
  · simp [hl]

end Q484.Smooth

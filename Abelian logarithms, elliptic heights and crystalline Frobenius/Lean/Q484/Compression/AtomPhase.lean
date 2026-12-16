import Q484.Compression.CosetAtom
import Q484.Smooth.LabelAction

noncomputable section
namespace Q484.Compression
open Q484.Smooth
open scoped Classical
variable {S σ τ : Type*} [AddCommGroup S] [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] {N : ℕ} [NeZero N]
    (H : AddSubgroup (τ → ZMod N)) [Fintype H] (T : AddSubgroup S) (f : H ≃ T)
    (full : Finset σ)

def atomLinear (z : ↥full → ((τ → ℤ) →+ ℂ)) (δ : ↥full → τ → ℤ)
    (proper : σ → ℂ) (i : σ) : ℂ :=
  if h : i ∈ full then z ⟨i,h⟩ (δ ⟨i,h⟩) else proper i

def atomPhase (a : ↥full → S → ((τ → ℤ) →+ ℂ)) (z : ↥full → ((τ → ℤ) →+ ℂ))
    (δ : ↥full → τ → ℤ) (proper : σ → ℂ) (c : ℂ) (t : ↥full → S) : ℂ × (σ → ℂ) :=
  (c + ∑ j, a j (t j) (δ j), atomLinear full z δ proper)

theorem atom_phase_spec (a : ↥full → S → ((τ → ℤ) →+ ℂ))
    (z : ↥full → ((τ → ℤ) →+ ℂ)) (δ : ↥full → τ → ℤ)
    (proper : σ → ℂ) (c : ℂ) (χ : ↥full → AddChar S ℂ)
    (ha : ∀ j s, Complex.exp (a j s (δ j)) = χ j s)
    (hχ : ∀ j t, χ j (f t).val = gridLabel H (δ j) t) :
    let e := cosetLabelEquiv H T f
    let v := atomPhase full a z δ proper c
    let b := atomLinear full z δ proper
    let d := fun p : ↥full → S ⧸ T => Complex.exp c * ∏ j, χ j (cosetRep T (p j))
    (∀ t, (v t).2 = b) ∧
    (∀ t, Complex.exp (v t).1 = d (fun j => (e (t j)).1) *
      ∏ j, gridLabel H (δ j) (e (t j)).2) ∧
    (∀ j : ↥full, b j.val = z j (δ j)) := by
  intro e v b d
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro t
    change Complex.exp (c + ∑ j, a j (t j) (δ j)) = _
    rw [Complex.exp_add, Complex.exp_sum]
    simp only [ha]
    exact coset_atom H T f χ δ hχ (Complex.exp c) t
  · intro j
    simp [b, atomLinear, j.property]

omit [AddCommGroup S] in
theorem atom_direction {n : ℕ}
    (a : ↥full → S → ((Fin n → ℤ) →+ ℂ)) (z : ↥full → ((Fin n → ℤ) →+ ℂ))
    (x : Fin n → ℤ) :
    atomPhase full a z (fun _ => -x) 0 0 = labelDirection full a z x := by
  funext t
  simp [atomPhase, labelDirection]
  funext i
  simp [atomLinear]

end Q484.Compression



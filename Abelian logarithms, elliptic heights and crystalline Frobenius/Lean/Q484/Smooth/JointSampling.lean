import Q484.Compression.ProductBounds

namespace Q484.Smooth
open Q484.Compression

variable {R X F P : Type*} [Fintype R] [DecidableEq R]
    [Fintype X] [DecidableEq X] [Fintype F] [DecidableEq F]

def jointIndex (f : R → P → F) (hf : Function.Injective (fun i r => f r i)) :
    P ↪ (R → F) := ⟨fun i r => f r i, hf⟩

noncomputable def jointMatrix (A : R → Matrix X F ℂ) : Matrix (R → X) (R → F) ℂ :=
  piMatrix (X := fun _ : R => F) (Y := fun _ : R => X) A

theorem jointMatrix_mul (D : R → Matrix F X ℂ) (A : R → Matrix X F ℂ)
    (h : ∀ r, D r * A r = 1) : jointMatrix D * jointMatrix A = 1 := by
  unfold jointMatrix
  rw [piMatrix_mul]
  simp only [h, piMatrix_one]

theorem jointMatrix_bound (A : R → Matrix X F ℂ) {b : ℝ}
    (h : ∀ r y i, ‖A r y i‖ ≤ b) (y : R → X) (i : R → F) :
    ‖jointMatrix A y i‖ ≤ b ^ Fintype.card R := by
  simpa [jointMatrix] using (piMatrix_norm_le (M := A) (R := fun _ : R => b)
    (X := fun _ => F) (Y := fun _ => X) h y i)

theorem jointColumn (A : R → Matrix X F ℂ) (f : R → P → F)
    (hf : Function.Injective (fun i r => f r i)) (y : R → X) (i : P) :
    jointMatrix A y (jointIndex f hf i) = ∏ r, A r (y r) (f r i) := rfl

theorem jointSampling (A : R → Matrix X F ℂ) (D : R → Matrix F X ℂ)
    (hda : ∀ r, D r * A r = 1) (had : ∀ r, A r * D r = 1)
    {b : ℝ} (ha : ∀ r y i, ‖A r y i‖ ≤ b) (hd : ∀ r i y, ‖D r i y‖ ≤ b)
    (f : R → P → F) (hf : Function.Injective (fun i r => f r i))
    (c : R → X → P → ℂ) (hc : ∀ r y i, A r y (f r i) = c r y i) :
    jointMatrix D * jointMatrix A = 1 ∧ jointMatrix A * jointMatrix D = 1 ∧
    (∀ y i, ‖jointMatrix A y i‖ ≤ b ^ Fintype.card R) ∧
    (∀ i y, ‖jointMatrix D i y‖ ≤ b ^ Fintype.card R) ∧
    (∀ y i, jointMatrix A y (jointIndex f hf i) = ∏ r, c r (y r) i) := by
  refine ⟨jointMatrix_mul D A hda, jointMatrix_mul A D had,
    jointMatrix_bound A ha, jointMatrix_bound D hd, ?_⟩
  intro y i
  rw [jointColumn]
  exact Finset.prod_congr rfl (fun r _ => hc r (y r) i)

end Q484.Smooth

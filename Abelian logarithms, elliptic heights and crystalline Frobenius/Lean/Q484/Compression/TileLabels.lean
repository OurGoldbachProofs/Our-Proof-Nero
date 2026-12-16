import Q484.Compression.Interior
import Q484.Compression.Tile

namespace Q484.Compression
variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup T]
  {m r : ℕ} (n : ι → ℕ) [∀ i, NeZero (n i)]

def frequency (base : Fin r → ι → ℤ) (j : Fin r × faceBox n) : ι → ℤ :=
  fun i => base j.1 i + (j.2 i).val

theorem interior_labels (base : Fin r → ι → ℤ)
    (retained : Fin r × faceBox n → Prop)
    (cover : ∀ j, j.1.val + 1 < r → retained j)
    (e : (AddChar T ℂ × Fin m) ≃ {j // retained j})
    (φ : (ι → ℤ) → T → ℂ) (z : (ι → ℤ) →+ ℂ)
    (hφ : ∀ u v t, φ (u + v) t = φ u t * φ v t)
    (label : ∀ x t, φ (frequency n base (e x).val) t = x.1 t)
    (δ : ι → ℤ) (j : Fin r × faceBox n) (hj : j ∉ paddedExceptions n δ r) :
    ∃ x y, (e x).val = j ∧ (e y).val = blockTranslation (signedFaceShift n δ) j ∧
      (∀ t, y.1 t = x.1 t * φ δ t) ∧
      z (frequency n base (e y).val) = z (frequency n base (e x).val) + z δ := by
  obtain ⟨hx, hy, hv⟩ := retained_interior n δ retained cover j hj
  let x := e.symm ⟨j,hx⟩
  let y := e.symm ⟨_,hy⟩
  have ex : (e x).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j,hx⟩)
  have ey : (e y).val = blockTranslation (signedFaceShift n δ) j :=
    congrArg Subtype.val (e.apply_symm_apply ⟨_,hy⟩)
  have hf : frequency n base (e y).val = frequency n base (e x).val + δ := by
    rw [ex,ey]
    funext i
    simp only [frequency, Pi.add_apply, hv, add_assoc]
    rfl
  refine ⟨x,y,ex,ey,?_,by rw [hf,map_add]⟩
  intro t
  rw [← label y t, ← label x t, hf, hφ]

end Q484.Compression

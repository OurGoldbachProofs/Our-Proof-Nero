import Q484.Tensor.ProbeGeometry

namespace Q484.Tensor
open Q484.Spectral
noncomputable section

variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (o : Fin r → Fin R)
    {Y : Type*} (d : Y → Y → ℝ) (f : ℝ × ℝ → Y)

def probeLocalMap (p : ℝ × ℝ) : Y :=
  f ((R : ℝ)⁻¹ • latticePoint x origin (fun j => (o j).val) + (R : ℝ)⁻¹ • p)

def probeLocalDistance (p q : ℝ × ℝ) : ℝ :=
  (R : ℝ) * d (probeLocalMap x origin o f p) (probeLocalMap x origin o f q)

theorem probeLocalShort (hR : 0 < R)
    (hf : ∀ p q, d (f p) (f q) ≤ cartesianLength p q) (p q : ℝ × ℝ) :
    probeLocalDistance x origin o d f p q ≤ cartesianLength p q := by
  unfold probeLocalDistance probeLocalMap
  refine (mul_le_mul_of_nonneg_left (hf _ _) (Nat.cast_nonneg R)).trans ?_
  rw [probeTranslateLength, mul_div_cancel₀ _ (by positivity : (R : ℝ) ≠ 0)]

variable {t : Finset (ℝ × ℝ)} (idx : ↥t ≃ Fin r) (hx : ∀ i : ↥t, x (idx i) = i.val)
include hx

theorem probeLocalMapAt (i : ↥t) :
    probeLocalMap x origin o f i.val =
      f (latticePhysical P x origin (latticeLocation P o (idx i))) := by
  rw [probePhysical, hx]
  rfl

theorem probeLocalAt (i j : ↥t) :
    probeLocalDistance x origin o d f i.val j.val =
      (R : ℝ) * d (f (latticePhysical P x origin (latticeLocation P o (idx i))))
        (f (latticePhysical P x origin (latticeLocation P o (idx j)))) := by
  rw [probeLocalDistance, probeLocalMapAt P x origin o f idx hx i,
    probeLocalMapAt P x origin o f idx hx j]

theorem probeExtension (hR : 0 < R)
    (hf : ∀ p q, d (f p) (f q) ≤ cartesianLength p q) :
    (∀ p q, probeLocalDistance x origin o d f p q ≤ cartesianLength p q) ∧
    ∀ i j : ↥t, probeLocalDistance x origin o d f i.val j.val =
      (R : ℝ) * d (f (latticePhysical P x origin (latticeLocation P o (idx i))))
        (f (latticePhysical P x origin (latticeLocation P o (idx j)))) :=
  ⟨probeLocalShort x origin o d f hR hf, probeLocalAt P x origin o d f idx hx⟩

end
end Q484.Tensor

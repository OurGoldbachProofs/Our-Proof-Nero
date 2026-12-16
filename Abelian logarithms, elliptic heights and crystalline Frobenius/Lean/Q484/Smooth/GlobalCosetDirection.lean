import Q484.Smooth.GlobalFull
import Q484.Readout.LabelGrid

namespace Q484.Smooth
open Q484.Readout Matrix

variable {α : Type} [Fintype α] [DecidableEq α] {d w : ℕ}
    (M : α → Matrix (Fin d) (Fin d) ℂ) (h : (α → Fin d) → ℂ)
    (A : Matrix (α → Fin d) (Fin w) ℤ) (D : Matrix (Fin w) (α → Fin d) ℤ)

theorem globalFullTransform_pure (z : α → Fin d → ℂ) (g : α → Fin d) :
    globalFullTransform M (fun k => ∏ a, z a (k a)) g =
      ∏ a, ((M a)ᵀ *ᵥ z a) (g a) := by
  unfold globalFullTransform
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Fintype.prod_sum (fun a j => M a j (g a) * z a j)]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib.symm

/-- A split integral inclusion determines the unique coset direction whenever
the transformed tensor belongs to its complex column space. -/
theorem globalCosetDirection_iff (hDA : D * A = 1) :
    (∃ V : Fin w → ℂ, globalFullTransform M h =
      fun g => ∑ i, (A g i : ℂ) * V i) ↔
    (A.map (Int.castRingHom ℂ)) *ᵥ ((D.map (Int.castRingHom ℂ)) *ᵥ
      globalFullTransform M h) = globalFullTransform M h := by
  have hd : D.map (Int.castRingHom ℂ) * A.map (Int.castRingHom ℂ) = 1 := by
    ext i j
    have he := congrArg (fun X : Matrix (Fin w) (Fin w) ℤ => (X i j : ℂ)) hDA
    by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using he
  constructor
  · rintro ⟨V, hV⟩
    change globalFullTransform M h = A.map (Int.castRingHom ℂ) *ᵥ V at hV
    have hleft : D.map (Int.castRingHom ℂ) *ᵥ (A.map (Int.castRingHom ℂ) *ᵥ V) = V := by
      rw [Matrix.mulVec_mulVec, hd, Matrix.one_mulVec]
    rw [hV, hleft]
  · intro hp
    exact ⟨D.map (Int.castRingHom ℂ) *ᵥ globalFullTransform M h, hp.symm⟩

theorem globalCosetDirection_pair {σ : Type} (full : Finset σ) (j : ↥full)
    (V : Fin w → ℂ)
    (hV : globalFullTransform M h = fun g => ∑ i, (A g i : ℂ) * V i)
    (δ : (α → Fin d) → ℤ) :
    gridLabelB full (fun _ => V) j (Aᵀ *ᵥ δ) =
      ∑ g, (δ g : ℂ) * globalFullTransform M h g := by
  change (∑ i, ((Aᵀ *ᵥ δ) i : ℂ) * V i) = _
  simp only [hV, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Int.cast_sum,
    Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by ring

end Q484.Smooth

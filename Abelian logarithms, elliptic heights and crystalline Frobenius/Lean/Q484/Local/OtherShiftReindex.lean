import Q484.Division.ReceivingGrid

open CategoryTheory AlgebraicGeometry NumberField Q484.Geometry Q484.Division Q484.Readout
open scoped CategoryTheory.MonObj Fin.CommRing

namespace Q484.Local

theorem otherShiftReindex {P F : Type} [Field F] [NumberField F] {g : ℕ}
    (S : Finset P) (eS : Fin (g+1) ≃ ↥S) (v : FinitePlace F) (H : ℝ) (φ : P → F)
    (h : ∃ c : Fin (g+1) → F, (1 : F) = ∑ r, c r * φ (eS r).val ∧
      ∀ r, v (c r) ≤ Real.exp H) :
    ∃ c : P → F, (1 : F) = ∑ t ∈ S, c t * φ t ∧
      ∀ t ∈ S, v (c t) ≤ Real.exp H := by
  classical
  obtain ⟨c,hc,hv⟩ := h
  let b : P → F := fun t => if ht : t ∈ S then c (eS.symm ⟨t,ht⟩) else 0
  refine ⟨b, hc.trans ?_, ?_⟩
  · calc
      _ = ∑ t : ↥S, b t.val * φ t.val := by
        apply Fintype.sum_equiv eS
        intro r
        simp [b, (eS r).property]
      _ = _ := Finset.sum_attach S (fun t => b t * φ t)
  · intro t ht
    simpa only [b, dif_pos ht] using hv (eS.symm ⟨t,ht⟩)

variable {K F P : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} (E : VectorExtension A) {n N : ℕ} [NeZero N]
    (label : (Fin n → ZMod N) →+ E.ambientPoints F)
    (f : P → Option (Fin n) → Fin n → ZMod N)

theorem otherShiftTranslate (Q : E.ambientPoints F) (x : FullGrid (Fin n) N)
    (j : Option (Fin n)) (a : P) :
    E.project _ (gridBlock Q label (x + gridTorsionEmbed (Fin n) N (f a)) j) =
      E.project _ (label (f a j)) + E.project _ (gridBlock Q label x j) := by
  rw [gridBlock_translate, map_add, add_comm]

theorem otherShiftTorsion (j : Option (Fin n)) (a : P) :
    N • E.project _ (label (f a j)) = 0 := by
  have h : N • f a j = 0 := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  rw [← map_nsmul, ← map_nsmul, h, map_zero, map_zero]

end Q484.Local

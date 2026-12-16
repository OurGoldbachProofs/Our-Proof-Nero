import Q473Plus.Cad.DominantMap

open UniformBombieriLang.BirationalTypes
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set

namespace Q473Plus.Cad

theorem dominant_rational_map {k L : Type} [Field k] [Field L] [Algebra k L] {n m : ℕ}
    (Y : Set (Fin n → k)) (ξ : Fin n → L)
    (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ y ∈ Y, eval y P = 0)
    (w : Fin m → L) (hw : ∀ i, ∃ a b : MvPolynomial (Fin n) k,
      aeval ξ b ≠ 0 ∧ w i = aeval ξ a / aeval ξ b)
    (W : IntermediateField k L) (gen : W = IntermediateField.adjoin k (Set.range w))
    (hne : W ≠ ⊥) (hg : GeneralType k W) :
    ∃ e, Dominates e Y := by
  classical
  choose a b hb ha using hw
  refine dominant_map Y ξ hξ
    (fun i => a i * ∏ j ∈ Finset.univ.erase i, b j)
    (∏ j, b j) W ?_ hne hg
  rw [gen]
  congr 2
  funext i
  have h : aeval ξ (∏ j ∈ Finset.univ.erase i, b j) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hb j
  rw [ha, ← Finset.prod_erase_mul Finset.univ b (Finset.mem_univ i), map_mul, map_mul]
  field_simp [hb i, h]

end Q473Plus.Cad

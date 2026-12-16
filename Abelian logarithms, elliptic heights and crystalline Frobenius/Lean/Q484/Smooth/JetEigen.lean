import Q484.Smooth.TensorJet
import Q484.Smooth.TensorLayers

namespace Q484.Smooth
open Matrix
open scoped Kronecker

theorem jet_eigen {R Y X : Type*} [Fintype R] [DecidableEq R] [Fintype Y]
    {d J T : ℕ} (M : Matrix Y Y ℂ) (w : R → List (Fin d))
    (C : Matrix (Y × (R → JetIndex d J)) X ℂ) (c : Matrix Y X ℂ)
    (z : X → R → Fin d → ℂ)
    (hC : ∀ y a x, C (y,a) x = c y x * tensorJetColumn J (z x) a)
    (hw : ∀ r, (w r).length ≤ T) (y : Y) (a : R → JetIndex d J) (x : X)
    (ha : a ∉ tensorBad R d J T) :
    ((M ⊗ₖ tensorJetWord ℂ J w) * C) (y,a) x =
      (((∏ r, ((w r).map (z x r)).prod) • M) * c) y x * tensorJetColumn J (z x) a := by
  have he := tensorJet_interior (z x) w a (fun r =>
    lt_of_le_of_lt (Nat.add_le_add_left (hw r) _) (tensorBad_compl ha r))
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  calc
    _ = M y u * c u x * (tensorJetWord ℂ J w *ᵥ tensorJetColumn J (z x)) a := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hC]
      change M y u * tensorJetWord ℂ J w a b *
        (c u x * tensorJetColumn J (z x) b) = _
      ring
    _ = _ := by rw [he, Matrix.smul_apply, smul_eq_mul]; ring

end Q484.Smooth

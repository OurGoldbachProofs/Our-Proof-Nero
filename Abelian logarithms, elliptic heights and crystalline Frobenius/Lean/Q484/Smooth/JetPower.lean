import Q484.Smooth.JetEigen
import Q484.Smooth.TaylorWord
import Q484.Smooth.JetSymbol

namespace Q484.Smooth
open scoped Kronecker

variable {R Y X α : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
    [Fintype α] {d J T : ℕ}

set_option maxHeartbeats 1600000 in
theorem jetPower (M : α → Matrix Y Y ℂ) (w : α → R → List (Fin d))
    (C : Matrix (Y × (R → JetIndex d J)) X ℂ) (c : Matrix Y X ℂ)
    (z : X → R → Fin d → ℂ)
    (hC : ∀ y a x, C (y,a) x = c y x * tensorJetColumn J (z x) a)
    (hw : ∀ i r, (w i r).length ≤ 1)
    (y : Y) (a : R → JetIndex d J) (x : X)
    (ha : a ∉ tensorBad R d J T) (n : ℕ) (hn : n ≤ T) :
    ((∑ i, M i ⊗ₖ tensorJetWord ℂ J (w i)) ^ n * C) (y,a) x =
      ((∑ i, (∏ r, ((w i r).map (z x r)).prod) • M i) ^ n * c) y x *
        tensorJetColumn J (z x) a := by
  rw [taylorWord, jetSymbol_pow, Matrix.sum_mul, Matrix.sum_mul,
    Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ =>
    jet_eigen _ _ C c z hC (fun r => (jetSymbol_length w hw u r).trans hn) y a x ha

noncomputable def jetSeries {I : Type*} [Fintype I] [DecidableEq I] (T : ℕ)
    (B : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ n ∈ Finset.range T, ((n.factorial : ℂ)⁻¹) • B ^ n

set_option maxHeartbeats 1600000 in
theorem jetSeries_apply (M : α → Matrix Y Y ℂ) (w : α → R → List (Fin d))
    (C : Matrix (Y × (R → JetIndex d J)) X ℂ) (c : Matrix Y X ℂ)
    (z : X → R → Fin d → ℂ)
    (hC : ∀ y a x, C (y,a) x = c y x * tensorJetColumn J (z x) a)
    (hw : ∀ i r, (w i r).length ≤ 1)
    (y : Y) (a : R → JetIndex d J) (x : X)
    (ha : a ∉ tensorBad R d J T) :
    (jetSeries T (∑ i, M i ⊗ₖ tensorJetWord ℂ J (w i)) * C) (y,a) x =
      (jetSeries T (∑ i, (∏ r, ((w i r).map (z x r)).prod) • M i) * c) y x *
        tensorJetColumn J (z x) a := by
  unfold jetSeries
  rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
    jetPower M w C c z hC hw y a x ha n (Finset.mem_range.mp hn).le, smul_mul_assoc]

end Q484.Smooth


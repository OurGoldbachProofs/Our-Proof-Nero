import Q484.Upper.PolyAssembly
import Q484.Upper.PolyWordFinite

namespace Q484.Upper
open MvPolynomial NumberField

theorem polyAssemblyFinite {Ξ R Y D A F V : Type} [Fintype R] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Field F] [NumberField F]
    (v : FinitePlace F) (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : Ξ × R → Matrix D D (MvPolynomial V F)) (mask : Ξ → Matrix Y Y F)
    (L : List Ξ) {B : ℝ} (hB : 1 ≤ B)
    (hA : ∀ l ∈ L, left l = true → ∀ r i j e, v ((U (l,r) i j).coeff e) ≤ B)
    (hm : ∀ l ∈ L, left l = false → ∀ i j, v (mask l i j) ≤ B)
    (i j : Y) (e : V →₀ ℕ) :
    v (((L.map (polyAssembly left key row U mask)).prod i j).coeff e) ≤
      (B ^ (Fintype.card R + 1)) ^ L.length := by
  classical
  have h1 : 1 ≤ B ^ (Fintype.card R + 1) := one_le_pow₀ hB
  have h0 := zero_le_one.trans h1
  refine polyWordFinite v (polyAssembly left key row U mask) L h1 ?_ i j e
  intro l hl x y a
  cases he : left l with
  | false =>
    simp only [polyAssembly, fusedLetter, Matrix.of_apply, he, Bool.false_eq_true,
      if_false, Matrix.map_apply, coeff_C]
    split
    · exact (hm l hl he x y).trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hB (Nat.succ_le_succ (Nat.zero_le (Fintype.card R))))
    · simpa using h0
  | true =>
    simp only [polyAssembly, fusedLetter, Matrix.of_apply, he, if_true]
    split
    · exact (polyTensorFinite v (fun r => U (l,r) (row x r) (row y r)) hB
        (fun r => hA l hl he r (row x r) (row y r)) a).trans
          (pow_le_pow_right₀ hB (Nat.le_succ _))
    · simpa using h0

end Q484.Upper

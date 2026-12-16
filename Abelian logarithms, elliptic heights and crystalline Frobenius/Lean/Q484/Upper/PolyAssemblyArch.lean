import Q484.Upper.PolyAssembly
import Q484.Upper.PolyWordArch
import Q484.Upper.PolyWordDegree

namespace Q484.Upper
open NumberField MvPolynomial

theorem polyAssemblyArch {Ξ R Y D A F V : Type} [Fintype R] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Field F] [NumberField F] [Fintype V]
    (v : InfinitePlace F) (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : Ξ × R → Matrix D D (MvPolynomial V F)) (mask : Ξ → Matrix Y Y F)
    (L : List Ξ) {B : ℝ} {degree : ℕ} (hB : 1 ≤ B)
    (hd : ∀ l ∈ L, left l = true → ∀ r i j, (U (l,r) i j).totalDegree ≤ degree)
    (hA : ∀ l ∈ L, left l = true → ∀ r i j e, ‖v.embedding ((U (l,r) i j).coeff e)‖ ≤ B)
    (hm : ∀ l ∈ L, left l = false → ∀ i j, ‖v.embedding (mask l i j)‖ ≤ B)
    (i j : Y) (e : V →₀ ℕ) :
    ‖v.embedding ((((L.map (polyAssembly left key row U mask)).prod i j)).coeff e)‖ ≤
      (max 1 (Fintype.card Y : ℝ) *
        (((Fintype.card R * degree : ℕ) : ℝ) + 1)^Fintype.card V *
        max B ((((degree:ℝ)+1)^Fintype.card V * B)^Fintype.card R))^L.length := by
  classical
  refine polyWordArch v (polyAssembly left key row U mask) L
    (D := Fintype.card R * degree) (hB.trans (le_max_left _ _)) ?_ ?_ i j e
  · intro l hl x y
    cases he : left l with
    | false => simp [polyAssembly, fusedLetter, he]
    | true =>
      by_cases hk : key x = key y
      · simp only [polyAssembly, fusedLetter, Matrix.of_apply, he, if_true, if_pos hk]
        exact polyTensorDegree (fun r => U (l,r) (row x r) (row y r))
          (fun r => hd l hl he r (row x r) (row y r))
      · simp [polyAssembly, fusedLetter, he, hk]
  · intro l hl x y d
    have hb₀ : 0 ≤ B := zero_le_one.trans hB
    cases he : left l with
    | false =>
      refine le_trans ?_ (le_max_left _ _)
      simp only [polyAssembly, fusedLetter, Matrix.of_apply, he, Bool.false_eq_true,
        if_false, Matrix.map_apply, MvPolynomial.coeff_C]
      split
      · exact hm l hl he x y
      · simpa using hb₀
    | true =>
      by_cases hk : key x = key y
      · simp only [polyAssembly, fusedLetter, Matrix.of_apply, he, if_true, if_pos hk]
        exact (polyTensorArch v (fun r => U (l,r) (row x r) (row y r)) hB
          (fun r => hd l hl he r (row x r) (row y r))
          (fun r => hA l hl he r (row x r) (row y r)) d).trans (le_max_right _ _)
      · refine le_trans ?_ (le_max_left _ _)
        simpa [polyAssembly, fusedLetter, he, hk] using hb₀

end Q484.Upper

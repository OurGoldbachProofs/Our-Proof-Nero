import Q484.Upper.PolyAssembly
import Q484.Upper.PolyWordDegree

namespace Q484.Upper
open MvPolynomial

theorem polyAssemblyDegree {Ξ R Y D A F V : Type} [Fintype R] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Field F] {degree : ℕ}
    (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : Ξ × R → Matrix D D (MvPolynomial V F)) (mask : Ξ → Matrix Y Y F)
    (L : List Ξ)
    (hU : ∀ l ∈ L, left l = true → ∀ r i j, (U (l,r) i j).totalDegree ≤ degree)
    (i j : Y) :
    ((L.map (polyAssembly left key row U mask)).prod i j).totalDegree ≤
      L.length * (Fintype.card R * degree) := by
  classical
  let B := fun l => if l ∈ L then polyAssembly left key row U mask l else 0
  have hmap : L.map (polyAssembly left key row U mask) = L.map B := by
    exact List.map_congr_left fun l hl => (if_pos hl).symm
  rw [hmap]
  refine polyWordDegree B L ?_ i j
  intro l x y
  by_cases hl : l ∈ L
  · cases he : left l with
    | false => simp [B, hl, polyAssembly, fusedLetter, he]
    | true =>
      by_cases hk : key x = key y
      · simp only [B, if_pos hl, polyAssembly, fusedLetter, Matrix.of_apply, he, if_true, if_pos hk]
        exact polyTensorDegree (fun r => U (l,r) (row x r) (row y r))
          (fun r => hU l hl he r (row x r) (row y r))
      · simp [B, hl, polyAssembly, fusedLetter, he, hk]
  · simp [B, hl]

end Q484.Upper
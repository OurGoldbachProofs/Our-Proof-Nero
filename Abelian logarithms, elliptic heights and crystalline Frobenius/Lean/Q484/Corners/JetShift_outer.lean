import Q484.Corners.JetShift
import Q484.Corners.CosetShift
import Q484.Tensor.Rank

namespace Q484.Corners
open Q484.Smooth Q484.Compression Q484.Tensor
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {α β G T Y X : Type} [Fintype α] [Fintype β] [Fintype G]
    [DecidableEq α] [DecidableEq β] [DecidableEq G]
    [Fintype T] [Fintype Y] [Fintype X] [DecidableEq T] [DecidableEq Y] [DecidableEq X]
    {d N k : ℕ} [NeZero N]
    (q : α × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (e : Fin k ≃ α × β × Fin d) (J : ℕ)

theorem jetShift_outer_eq
    (U : Matrix X (T × Y × (α × β → JetIndex d J × G)) ℂ)
    (R : Matrix (T × Y × (α × β → JetIndex d J × G)) X ℂ)
    (b : Fin k → ℤ) :
    let E := Equiv.prodCongr (Equiv.refl Y) (jetBoxEquiv q hq e J)
    let V := U.submatrix id (Prod.map id E)
    let A := R.submatrix (Prod.map id E) id
    U * registerShift T (registerShift Y (jetShift q e J b)) * R =
      V * registerShift T (registerShift Y (globalMatrix N (jetOrigin (J := J) N e) (-b) 1)) * A := by
  intro E V A
  let g := Equiv.prodCongr (Equiv.refl T) E
  let M := registerShift T (registerShift Y (jetShift q e J b))
  have he : M.submatrix g g =
      registerShift T (registerShift Y (globalMatrix N (jetOrigin (J := J) N e) (-b) 1)) := by
    rw [← jetShift_reindex q hq e J b]
    rfl
  rw [← he]
  exact (reorder_mul g U M R).symm

/-- Add the original rank error to the boundary rank from cosetShift_rank.
No further entrywise perturbation is needed for this letter. -/
theorem jetShift_outer {K : Type} [Ring K] (τ : K →+* ℂ) (Z : Matrix X X K)
    (U : Matrix X (T × Y × (α × β → JetIndex d J × G)) ℂ)
    (R : Matrix (T × Y × (α × β → JetIndex d J × G)) X ℂ)
    (b : Fin k → ℤ) (B : Matrix X X ℂ) (r : ℕ)
    (h₀ : (Z.map τ - U * registerShift T (registerShift Y (jetShift q e J b)) * R).rank ≤ r)
    (h₁ :
      let E := Equiv.prodCongr (Equiv.refl Y) (jetBoxEquiv q hq e J)
      let V := U.submatrix id (Prod.map id E)
      let A := R.submatrix (Prod.map id E) id
      (V * registerShift T (registerShift Y (globalMatrix N (jetOrigin (J := J) N e) (-b) 1)) * A -
        B).rank * N ≤ Fintype.card X * ∑ i, (b i).natAbs) :
    ∃ L E : Matrix X X ℂ, Z.map τ = B + L + E ∧
      L.rank ≤ r + (Fintype.card X * ∑ i, (b i).natAbs) / N ∧ E = 0 := by
  let M := U * registerShift T (registerShift Y (jetShift q e J b)) * R
  have hM : (M - B).rank ≤ (Fintype.card X * ∑ i, (b i).natAbs) / N := by
    apply (Nat.le_div_iff_mul_le (NeZero.pos N)).mpr
    unfold M
    rw [jetShift_outer_eq q hq e J U R b]
    exact h₁
  refine ⟨(Z.map τ - M) + (M - B), 0, ?_, ?_, rfl⟩
  · abel
  · exact (rankSumBound _ _).trans (Nat.add_le_add h₀ hM)

end Q484.Corners


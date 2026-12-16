import Q484.Smooth.GlobalShiftExact
import Q484.Corners.JetShift_outer
import Q484.Smooth.GlobalShiftCommute
import Q484.Corners.CosetShift
import Q484.Tensor.Rank

namespace Q484.Smooth
open Q484.Corners Q484.Compression Q484.Tensor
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

theorem globalShift_subbox
    (U : Matrix X (T × Y × (α × β → JetIndex d J × G)) ℂ)
    (R : Matrix (T × Y × (α × β → JetIndex d J × G)) X ℂ)
    (C D : Matrix T T ℂ) (h : C * D = 1) (b : Fin k → ℤ)
    (hUR : U * R = 1) (hRU : R * U = 1) (Z : Matrix X X ℂ)
    (hc : ∀ i a y w x, x ∉ crossingRows N (-b) →
      (Z * U) i (a,y,jetBoxEquiv q hq e J (w,x)) =
        U i (a,y,jetBoxEquiv q hq e J (w,shiftLetters N (-b) x)))
    (r side : ℕ) (hs : side ≤ N) (hb : 2 * r^3 * (5 * ∑ i, (b i).natAbs) ≤ side) :
    let E := Equiv.prodCongr (Equiv.refl Y) (jetBoxEquiv q hq e J)
    let V := (U * Matrix.blockDiagonal (fun _ : Y × (α × β → JetIndex d J × G) => C)).submatrix id (Prod.map id E)
    let A := (Matrix.blockDiagonal (fun _ : Y × (α × β → JetIndex d J × G) => D) * R).submatrix (Prod.map id E) id
    ∃ o : (α × β → JetIndex d J) → Fin k → ℤ, Function.Injective (boxPosition (N := N) o) ∧
      2 * r^3 * (5 * ∑ i, (b i).natAbs) ≤ side ∧
      2 * r^3 * (Z - V * registerShift T (registerShift Y (globalMatrix N o (-b) 1)) * A).rank ≤
        Fintype.card X := by
  intro E V A
  refine ⟨jetOrigin N e,jetBox_injective (N := N) (J := J) e,hb,?_⟩
  have he := globalShift_outer_eq q hq e J U R C D h b
  have hr := globalShift_exact_rank q hq e J U R hUR Z b hc
  have hd := (Matrix.rank_mul_le_left R U).trans R.rank_le_card_width
  rw [hRU,Matrix.rank_one] at hd
  have hf : 2 * r^3 * (∑ i, (b i).natAbs) ≤ N :=
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))).trans (hb.trans hs)
  rw [he] at hr
  apply Nat.le_of_mul_le_mul_right _ (NeZero.pos N)
  rw [Nat.mul_assoc]
  refine (Nat.mul_le_mul_left _ hr).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul hd hf

end Q484.Smooth

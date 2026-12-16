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

theorem globalShift_subbox_error
    (U : Matrix X (T × Y × (α × β → JetIndex d J × G)) ℂ)
    (R : Matrix (T × Y × (α × β → JetIndex d J × G)) X ℂ)
    (C D : Matrix T T ℂ) (h : C * D = 1) (b : Fin k → ℤ)
    (hUR : U * R = 1) (hRU : R * U = 1) (Z : Matrix X X ℂ)
    (Z₀ L₀ E₀ : Matrix X X ℂ) (hZ : Z₀ = Z + L₀ + E₀)
    {ε : ℝ} (hE : ∀ i j, ‖E₀ i j‖ ≤ ε)
    (hc : ∀ i a y w x, x ∉ crossingRows N (-b) →
      (Z * U) i (a,y,jetBoxEquiv q hq e J (w,x)) =
        U i (a,y,jetBoxEquiv q hq e J (w,shiftLetters N (-b) x)))
    (r side : ℕ) (hL : 4 * r^3 * L₀.rank ≤ Fintype.card X) (hs : side ≤ N) (hb : 2 * r^3 * (5 * ∑ i, (b i).natAbs) ≤ side) :
    let E := Equiv.prodCongr (Equiv.refl Y) (jetBoxEquiv q hq e J)
    let V := (U * Matrix.blockDiagonal (fun _ : Y × (α × β → JetIndex d J × G) => C)).submatrix id (Prod.map id E)
    let A := (Matrix.blockDiagonal (fun _ : Y × (α × β → JetIndex d J × G) => D) * R).submatrix (Prod.map id E) id
    ∃ o : (α × β → JetIndex d J) → Fin k → ℤ, Function.Injective (boxPosition (N := N) o) ∧
      2 * r^3 * (5 * ∑ i, (b i).natAbs) ≤ side ∧
      ∃ L E₀' : Matrix X X ℂ,
        Z₀ - V * registerShift T (registerShift Y (globalMatrix N o (-b) 1)) * A = L + E₀' ∧
        2 * r^3 * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E₀' i j‖ ≤ ε := by
  intro E V A
  refine ⟨jetOrigin N e,jetBox_injective (N := N) (J := J) e,hb,?_⟩
  let P := V * registerShift T (registerShift Y
    (globalMatrix N (jetOrigin (J := J) N e) (-b) 1)) * A
  refine ⟨Z - P + L₀,E₀,?_,?_,hE⟩
  · change Z₀ - P = _
    rw [hZ]
    abel
  have he := globalShift_outer_eq q hq e J U R C D h b
  have hr := globalShift_exact_rank q hq e J U R hUR Z b hc
  have hd := (Matrix.rank_mul_le_left R U).trans R.rank_le_card_width
  rw [hRU,Matrix.rank_one] at hd
  have hf : 4 * r^3 * (∑ i, (b i).natAbs) ≤ N := by
    apply le_trans _ (hb.trans hs)
    rw [show 2 * r^3 * (5 * ∑ i, (b i).natAbs) = 10 * r^3 * (∑ i, (b i).natAbs) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  rw [he] at hr
  have hm : 4 * r^3 * (Z - P).rank ≤ Fintype.card X := by
    apply Nat.le_of_mul_le_mul_right _ (NeZero.pos N)
    rw [Nat.mul_assoc]
    refine (Nat.mul_le_mul_left _ hr).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul hd hf
  refine (Nat.mul_le_mul_left _ (rankSumBound _ _)).trans ?_
  rw [Nat.mul_add]
  have h₁ : 4 * r^3 * (Z - P).rank = 2 * (2 * r^3 * (Z - P).rank) := by ring
  have h₂ : 4 * r^3 * L₀.rank = 2 * (2 * r^3 * L₀.rank) := by ring
  omega

end Q484.Smooth

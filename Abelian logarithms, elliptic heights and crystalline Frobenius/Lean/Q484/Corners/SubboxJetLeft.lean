import Q484.Corners.JetShift_outer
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

theorem subbox_jet_left {K : Type} [Ring K] (τ : K →+* ℂ) (Z : Matrix X X K)
    (U : Matrix X (T × Y × (α × β → JetIndex d J × G)) ℂ)
    (R : Matrix (T × Y × (α × β → JetIndex d J × G)) X ℂ)
    (b : Fin k → ℤ) (r side : ℕ)
    (hb : 2 * r^3 * (5 * ∑ i, (b i).natAbs) ≤ side)
    (hz : 2 * r^3 * (Z.map τ -
      U * registerShift T (registerShift Y (jetShift q e J b)) * R).rank ≤ Fintype.card X) :
    let E := Equiv.prodCongr (Equiv.refl Y) (jetBoxEquiv q hq e J)
    let V := U.submatrix id (Prod.map id E)
    let A := R.submatrix (Prod.map id E) id
    ∃ o : (α × β → JetIndex d J) → Fin k → ℤ, Function.Injective (boxPosition (N := N) o) ∧
      2 * r^3 * (5 * ∑ i, (b i).natAbs) ≤ side ∧
      2 * r^3 * (Z.map τ - V * registerShift T
        (registerShift Y (globalMatrix N o (-b) 1)) * A).rank ≤ Fintype.card X := by
  intro E V A
  rw [jetShift_outer_eq q hq e J U R b] at hz
  exact ⟨jetOrigin (J := J) N e, jetBox_injective (N := N) (J := J) e, hb, hz⟩

end Q484.Corners

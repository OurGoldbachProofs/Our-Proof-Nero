import Q484.Smooth.GlobalShiftColumn
import Q484.Smooth.GlobalShiftOuter
import Q484.Compression.Columns

namespace Q484.Smooth
open Q484.Compression Q484.Corners
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096

variable {α β G T Y X : Type} [Fintype α] [Fintype β] [Fintype G]
    [DecidableEq α] [DecidableEq β] [DecidableEq G]
    [Fintype T] [Fintype Y] [Fintype X] [DecidableEq T] [DecidableEq Y] [DecidableEq X]
    {d N k : ℕ} [NeZero N]
    (q : α × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (e : Fin k ≃ α × β × Fin d) (J : ℕ)

theorem globalShift_exact_rank
    (U : Matrix X (T × Y × (α × β → JetIndex d J × G)) ℂ)
    (R : Matrix (T × Y × (α × β → JetIndex d J × G)) X ℂ)
    (hUR : U * R = 1) (Z : Matrix X X ℂ) (b : Fin k → ℤ)
    (hc : ∀ i a y w x, x ∉ crossingRows N (-b) →
      (Z * U) i (a,y,jetBoxEquiv q hq e J (w,x)) =
        U i (a,y,jetBoxEquiv q hq e J (w,shiftLetters N (-b) x))) :
    (Z - U * registerShift T (registerShift Y (jetShift q e J b)) * R).rank * N ≤
      Fintype.card (T × Y × (α × β → JetIndex d J × G)) * ∑ i, (b i).natAbs := by
  let f := (Equiv.refl T).prodCongr ((Equiv.refl Y).prodCongr (jetBoxEquiv q hq e J))
  let bad := (Finset.univ : Finset T) ×ˢ ((Finset.univ : Finset Y) ×ˢ
    ((Finset.univ : Finset (α × β → JetIndex d J)) ×ˢ crossingRows N (-b)))
  let A := registerShift T (registerShift Y (jetShift q e J b))
  have hr : (Z * U - U * A).rank ≤ (bad.map f.toEmbedding).card := by
    apply rank_sub_le_bad_card
    intro j hj i
    obtain ⟨⟨a,y,w,x⟩,rfl⟩ := f.surjective j
    have hx : x ∉ crossingRows N (-b) := by
      intro h
      exact hj (Finset.mem_map.mpr ⟨(a,y,w,x),by simpa only [bad, Finset.mem_product,
        Finset.mem_univ,true_and] using h,rfl⟩)
    exact (hc i a y w x hx).trans (globalShiftColumn_inside q hq e b U i a y w x hx).symm
  have he : Z - U * A * R = (Z * U - U * A) * R := by
    rw [Matrix.sub_mul, Matrix.mul_assoc Z U R,hUR, Matrix.mul_one]
  change (Z - U * A * R).rank * N ≤ _
  rw [he]
  refine (Nat.mul_le_mul_right N ((Matrix.rank_mul_le_left _ _).trans hr)).trans ?_
  rw [Finset.card_map, ← Fintype.card_congr f]
  simp only [bad, Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (by simpa using crossingRows_card N (-b))))

end Q484.Smooth


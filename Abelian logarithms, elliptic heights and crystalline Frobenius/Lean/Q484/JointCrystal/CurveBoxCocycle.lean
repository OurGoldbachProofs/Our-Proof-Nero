import Q484.JointCrystal.CurveBoxSectionExtend
import Q484.Height.Cocycle

namespace Q484.JointCrystal
open Q484.Height
set_option maxHeartbeats 1200000

theorem curveBoxCocycle {A E V L J : Type} [AddCommGroup A] [AddCommGroup E]
    [AddCommGroup V] [Finite A] [Field L] (size : 7 ≤ Nat.card A)
    (p : E →+ V) (inc : A →+ V) (coord : E → J → L) (H : J → A → L)
    (hn : ∀ j x, x ≠ 0 → H j x ≠ 0)
    (chart : ∀ x : A, x ≠ 0 → ∀ z : J → L, (∀ j, z j ≠ 0) →
      ∃! y : E, p y = inc x ∧ ∀ j, coord y j = z j)
    (law : ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
      ∀ u v : E, p u = inc x → p v = inc y → ∀ j,
      coord (u + v) j = coord u j * coord v j * poincareCocycle (H j) x y) :
    ∃ s : A →+ E, (∀ x, p (s x) = inc x) ∧ ∀ x, x ≠ 0 → ∀ j, coord (s x) j = H j x := by
  classical
  have lift : ∀ x, ∃ y, p y = inc x ∧ (x = 0 → y = 0) ∧
      (x ≠ 0 → ∀ j, coord y j = H j x) := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx], fun _ => rfl, fun h => (h hx).elim⟩
    obtain ⟨y,hy,_⟩ := chart x hx (fun j => H j x) (fun j => hn j x hx)
    exact ⟨y,hy.1,fun h => (hx h).elim,fun _ => hy.2⟩
  choose f hf using lift
  have add : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y → f (x + y) = f x + f y := by
    intro x y hx hy hxy hneg
    have h : x + y ≠ 0 := fun e => hneg (eq_neg_of_add_eq_zero_left e)
    apply (chart (x+y) h (fun j => H j (x+y)) (fun j => hn j _ h)).unique
    · exact ⟨(hf _).1,(hf _).2.2 h⟩
    refine ⟨by rw [map_add,(hf x).1,(hf y).1,map_add], ?_⟩
    intro j
    rw [law x y hx hy hxy hneg _ _ (hf x).1 (hf y).1 j,
      (hf x).2.2 hx j, (hf y).2.2 hy j, poincareCocycle,
      mul_div_cancel₀ _ (mul_ne_zero (hn j x hx) (hn j y hy))]
  exact ⟨AddMonoidHom.mk' f (curveBoxSectionExtend size f ((hf 0).2.1 rfl) add),
    fun x => (hf x).1, fun x => (hf x).2.2⟩

end Q484.JointCrystal

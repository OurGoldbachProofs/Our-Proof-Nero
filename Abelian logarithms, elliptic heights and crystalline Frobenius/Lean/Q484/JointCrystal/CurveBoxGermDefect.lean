import Q484.JointCrystal.CurveBoxGermExtend
import Q484.JointCrystal.CurveBoxGermSymm

namespace Q484.JointCrystal

theorem curveBoxGermDefect {A B K : Type*} [AddCommGroup A] [Infinite A]
    [AddCommGroup B] [AddCommGroup K] (i : K →+ B) (hi : Function.Injective i)
    (T : A → B →+ B) (act : ∀ x y u, T (x+y) u = T x (T y u))
    (idT : ∀ u, T 0 u = u) (fixT : ∀ x k, T x (i k) = i k)
    (F : A → B) (zero : F 0 = 0) (m : A → A → K) (symm : ∀ x y, m x y = m y x)
    (slope : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
      F x + T x (F y) = i (m x y) + F (x+y)) :
    ∃ d : A → A → K, (∀ x, d 0 x = 0) ∧ (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x y + d (x+y) z = d y z + d x (y+z)) ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y → d x y = m x y) := by
  have mem : ∀ x y, ∃ k, i k = F x + T x (F y) - F (x+y) := by
    apply curveBoxGermExtend T i.range F act idT _ zero
    · intro x y hx hy ne op
      exact ⟨m x y, by rw [slope x y hx hy ne op, add_sub_cancel_right]⟩
    · rintro x _ ⟨k,rfl⟩
      exact fixT x k
  choose d hd using mem
  have left (x : A) : d 0 x = 0 := hi (by rw [hd,map_zero,zero,idT,zero_add,zero_add,sub_self])
  have right (x : A) : d x 0 = 0 := hi (by simp [hd,zero])
  have coc (x y z : A) : d x y + d (x+y) z = d y z + d x (y+z) := by
    apply hi
    have e := congrArg (T x) (hd y z)
    rw [fixT,map_sub,map_add,← act] at e
    rw [map_add,map_add,e,hd,hd,hd,add_assoc x y z]
    abel
  have gen (x y : A) (hx : x ≠ 0) (hy : y ≠ 0) (ne : x ≠ y) (op : x ≠ -y) :
      d x y = m x y := hi (by rw [hd,slope x y hx hy ne op,add_sub_cancel_right])
  refine ⟨d,left,curveBoxGermSymm d left right coc ?_,coc,gen⟩
  intro x y hx hy ne op
  rw [gen x y hx hy ne op,gen y x hy hx ne.symm (fun e => op (by rw [e,neg_neg])),symm]

end Q484.JointCrystal

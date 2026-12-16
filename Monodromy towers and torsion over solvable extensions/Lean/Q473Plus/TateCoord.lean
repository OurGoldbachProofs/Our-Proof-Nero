import Q473Plus.QuotientTowerEquiv
import Q473.PrimeBridge.Lift

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge

variable {p : ℕ} [Fact p.Prime] {N X : Type*} [AddCommGroup X]

abbrev fullTate (X : Type*) [AddCommGroup X] (p : ℕ) :=
  quotientTate (0 : X →+ X) p

def component (a : fullTate X p) (n : ℕ) : killedBy X p n :=
  ⟨a.val n, by
    change p^n • a.val n = 0
    simpa using (tate_step a n 0).trans a.property.1⟩

theorem tate_lift_coord (E : LayerCoordinates p N X) (a : fullTate X p) (i : N) :
    ∃! x : ℤ_[p], ∀ n (hn : 0 < n),
      PadicInt.toZModPow n x = E.coord n hn (component a n) i := by
  apply existsUnique_padic_lift
  intro m n hm hmn
  apply E.compatible m n hm hmn
  change p^(n-m) • a.val n = a.val m
  simpa only [Nat.add_sub_of_le hmn] using tate_step a (n-m) m

noncomputable def tateCoord (E : LayerCoordinates p N X) :
    fullTate X p →+ (N → ℤ_[p]) where
  toFun a i := (tate_lift_coord E a i).exists.choose
  map_zero' := by
    funext i
    apply padic_ext_positive
    intro n hn
    rw [(tate_lift_coord E 0 i).exists.choose_spec n hn]
    rw [show component (0 : fullTate X p) n = 0 from rfl,map_zero]
    simp
  map_add' a b := by
    funext i
    apply padic_ext_positive
    intro n hn
    rw [(tate_lift_coord E (a+b) i).exists.choose_spec n hn,Pi.add_apply,map_add,
      (tate_lift_coord E a i).exists.choose_spec n hn,(tate_lift_coord E b i).exists.choose_spec n hn]
    rw [show component (a+b) n = component a n + component b n from rfl,map_add]
    rfl

theorem tateCoord_spec (E : LayerCoordinates p N X) (a : fullTate X p)
    (n : ℕ) (hn : 0 < n) (i : N) :
    PadicInt.toZModPow n (tateCoord E a i) = E.coord n hn (component a n) i :=
  (tate_lift_coord E a i).exists.choose_spec n hn

theorem tateCoord_injective (E : LayerCoordinates p N X) : Function.Injective (tateCoord E) := by
  intro a b h
  apply Subtype.ext
  funext n
  by_cases hn : 0 < n
  · have e : component a n = component b n := by
      apply (E.coord n hn).injective
      funext i
      rw [← tateCoord_spec,← tateCoord_spec,h]
    exact congrArg Subtype.val e
  · rw [Nat.eq_zero_of_not_pos hn,a.property.1,b.property.1]

end Q473Plus


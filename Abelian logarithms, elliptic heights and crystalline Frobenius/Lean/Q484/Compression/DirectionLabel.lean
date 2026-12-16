import Q484.Compression.GridLabels
import Q484.Compression.DirectionForm

noncomputable section
namespace Q484.Compression

variable {γ ι : Type*} [Fintype γ]

theorem directionDelta_character (χ : AddChar (ι → ℤ) ℂ) (v : γ → ι → ℤ)
    (x : γ → ℤ) :
    χ (directionDelta v x) = ∏ g, χ (v g) ^ x g := by
  classical
  have h : directionDelta v x = ∑ g, x g • v g := by
    funext t
    rw [directionDelta, Finset.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
  rw [h]
  induction (Finset.univ : Finset γ) using Finset.induction_on with
  | empty => simp
  | @insert g s hg ih =>
    rw [Finset.sum_insert hg, Finset.prod_insert hg, AddChar.map_add_eq_mul,
      AddChar.map_zsmul_eq_zpow, ih]

variable [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]
    (H : AddSubgroup (ι → ZMod N)) [Fintype H]

def gridLabelCharacter (t : H) : AddChar (ι → ℤ) ℂ where
  toFun v := gridLabel H v t
  map_add_eq_mul' u v := gridLabel_add H u v t
  map_zero_eq_one' := by
    change (∏ i, ZMod.stdAddChar ((((0 : ι → ℤ) i) : ZMod N) * t.val i)) = 1
    simp

theorem gridLabel_directionDelta (v : γ → ι → ℤ) (x : γ → ℤ) (t : H) :
    gridLabel H (directionDelta v x) t = ∏ g, gridLabel H (v g) t ^ x g :=
  directionDelta_character (gridLabelCharacter H t) v x

end Q484.Compression

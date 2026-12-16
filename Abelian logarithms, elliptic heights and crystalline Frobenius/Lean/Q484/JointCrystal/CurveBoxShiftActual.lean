import Q484.JointCrystal.CurveBoxShiftData
import Q484.JointCrystal.CurveBoxShiftDisjoint
import Q484.JointCrystal.CurveBoxShortChord
import Q484.JointCrystal.CurveBoxSlopeCocycle

namespace Q484.JointCrystal
open Q484.Crystal
noncomputable section
set_option maxHeartbeats 2400000

variable {K A L V : Type} [NormedField K] [DecidableEq K]
    [AddCommGroup A] [AddCommGroup L] [AddCommGroup V]

def curveBoxShiftActual (D : CurveBoxShort K V) (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (T : A →+ W.Point) (l : L →+ W.Point) (hi : Function.Injective T)
    (ht : ∀ a, ∃ n : ℕ, 0 < n ∧ n • a = (0 : A))
    (hl : ∀ z (n : ℕ), 0 < n → n • l z = 0 → l z = 0)
    (b : A → L → K)
    (bound : ∀ a, a ≠ 0 → ∀ z, ‖affineCoords W (T a + l z) false‖ ≤ D.B ∧
      ‖2 * affineCoords W (T a + l z) true‖ ≤ D.B ∧ ‖b a z‖ ≤ D.B)
    (add : ∀ a d, a ≠ 0 → d ≠ 0 → a ≠ d → a ≠ -d → ∀ z w,
      b (a+d) (z+w) = b a z + b d w - curveBoxSlope W (T a + l z) (T d + l w)) :
    CurveBoxShiftData D A L where
  x := fun a z => affineCoords W (T a + l z) false
  y := fun a z => 2 * affineCoords W (T a + l z) true
  b := b
  m := fun a d z w => curveBoxSlope W (T a + l z) (T d + l w)
  eqn := by
    intro a ha z
    rw [hg₂,hg₃]
    exact curveBoxShortEqn W h₁ h₂ h₃ _ (curveBoxShiftNonzero T l hi ht hl ha z)
  bound := bound
  chord := by
    intro a d ha hd ne op z w
    obtain ⟨hp,hq,hne,hop⟩ := curveBoxShiftDisjoint T l hi ht hl ha hd ne op z w
    obtain ⟨hx,hm,hs,hy⟩ := curveBoxShortChord W h₁ h₂ h₃ _ _ hp hq hne hop
    have e : T (a+d) + l (z+w) = (T a + l z) + (T d + l w) := by
      rw [map_add,map_add,add_add_add_comm]
    refine ⟨hx,hm,?_,?_,add a d ha hd ne op z w⟩
    · rw [e]
      exact hs
    · rw [e]
      exact hy

end
end Q484.JointCrystal

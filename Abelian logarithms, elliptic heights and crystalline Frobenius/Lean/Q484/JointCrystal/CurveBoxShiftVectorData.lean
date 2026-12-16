import Q484.JointCrystal.CurveBoxShiftIntegral
import Q484.JointCrystal.CurveBoxShiftActual
import Q484.JointCrystal.CurveBoxShiftVector

namespace Q484.JointCrystal
open Q484.Crystal
noncomputable section
set_option maxHeartbeats 3000000

def curveBoxShiftVectorData {K A L V G : Type} [NormedField K] [IsUltrametricDist K]
    [DecidableEq K] [AddCommGroup A] [AddCommGroup L] [AddCommGroup V] [AddCommGroup G]
    (D : CurveBoxShort K G) (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1)
    (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (π : V →+ W.Point) (b vertical : V → K) (T : A →+ V) (l : L →+ V)
    (hi : Function.Injective (π.comp T))
    (ht : ∀ a, ∃ n : ℕ, 0 < n ∧ n • a = (0 : A))
    (hl : ∀ z (n : ℕ), 0 < n → n • π (l z) = 0 → π (l z) = 0)
    (add : ∀ u v, π u ≠ 0 → π v ≠ 0 →
      affineCoords W (π u) false ≠ affineCoords W (π v) false →
      b (u+v) = b u + b v - curveBoxSlope W (π u) (π v))
    (hv : ∀ u v, π u ≠ 0 → π v = 0 → b (u+v) = b u + vertical v)
    (tors : ∀ a, a ≠ 0 → ‖affineCoords W (π (T a)) false‖ ≤ 1 ∧ ‖b (T a)‖ ≤ 1)
    (zero : ∀ z, π (l z) = 0 → ‖vertical (l z)‖ ≤ 1)
    (near : ∀ z, π (l z) ≠ 0 → 1 < ‖affineCoords W (π (l z)) false‖ ∧
      ‖b (l z) - affineCoords W (π (l z)) true / affineCoords W (π (l z)) false‖ ≤ 1) :
    CurveBoxShiftData D A L := by
  refine curveBoxShiftActual D W h₁ h₂ h₃ hg₂ hg₃ (π.comp T) (π.comp l) hi ht hl
    (fun a z => b (T a + l z)) ?_ (curveBoxShiftVectorAdd W π b T l hi ht hl add)
  intro a ha' z
  have hp : π (T a) ≠ 0 := fun e => ha' (hi (e.trans (map_zero (π.comp T)).symm))
  obtain ⟨small,h⟩ := tors a ha'
  obtain ⟨x,y,v⟩ := curveBoxShiftIntegral W h₁ h₂ h₃ ha hb (π (T a)) (π (l z)) hp small
    (b (T a)) (if π (l z) = 0 then vertical (l z) else b (l z)) (b (T a + l z)) h
    (fun hz => by rw [if_pos hz]; exact ⟨zero z hz,hv _ _ hp hz⟩)
    (fun hz => by
      rw [if_neg hz]
      exact ⟨(near z hz).1,(near z hz).2,curveBoxShiftVectorNonvertical W π b T l hi ht hl add ha' hz⟩)
  exact ⟨x.trans D.hB,y.trans D.hB,v.trans D.hB⟩

end
end Q484.JointCrystal

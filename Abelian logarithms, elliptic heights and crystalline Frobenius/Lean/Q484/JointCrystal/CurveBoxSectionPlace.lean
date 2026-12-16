import Q484.JointCrystal.CurveBoxLocalPlace
import Q484.JointCrystal.CurveBoxSectionSum

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.Upper
noncomputable section
set_option maxHeartbeats 2600000

theorem curveBoxSectionPlace {I E E' A D Y L : Type} [LinearOrder I] [Fintype I]
    [AddCommGroup E] [AddCommGroup E'] [AddCommGroup A]
    [AddCommGroup D] [AddCommGroup Y] [Field L] (N : ℕ) [NeZero N]
    (P Q : E) (hQ : N • Q = P) (j : E →+ E') (hj : Function.Injective j)
    (R' : E') (hR' : N • R' = j P)
    (b : killedBy N E ≃+ TorsionCoords I N)
    (i : (PairIndex I → Additive Lˣ) →+ E') (p : E' →+ (I → A))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (r : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (s : I → killedBy N A →+ E')
    (hs : ∀ k (v : killedBy N A), p (s k v) = Pi.single k v.val)
    (β₀ : killedBy N D ≃+ ZMod N × ZMod N) (β : killedBy N A ≃+ ZMod N × ZMod N)
    (t₀ : killedBy N D ≃+ killedBy N Y) (t : killedBy N A ≃+ killedBy N Y)
    (δ : killedBy N Y ≃+ ZMod N × ZMod N) :
    ∃ u : CoordinateAut (Col I (PairIndex I)) N,
      ∀ x, let a := columnSplit I N x
      let y := splitPureCopies I (ZMod N) (u x)
      y.1.1 = a.1.1 ∧
      j ((b.symm a.1.2).val + a.1.1.val • Q) =
        (∑ k, s k ((t.trans δ).symm (y.1.2.1 k))) +
        i ((coordinateKilledBy N (PairIndex I) r).symm y.1.2.2).val + a.1.1.val • R' ∧
      ∀ k, δ.symm (y.2.1 0 k, y.2.1 1 k) = t₀ (β₀.symm (a.2.1 0 k,a.2.1 1 k)) ∧
        δ.symm (y.2.2 0 k,y.2.2 1 k) = t (β.symm (a.2.2 0 k,a.2.2 1 k)) := by
  obtain ⟨u,hu⟩ := curveBoxLocalPlace N P Q hQ j hj R' hR' b i p hi hex r
    (curveBoxSectionSum N s) (curveBoxSectionSum_proj N s p hs) β₀ β t₀ t δ
  refine ⟨u,?_⟩
  intro x
  exact hu x

end
end Q484.JointCrystal

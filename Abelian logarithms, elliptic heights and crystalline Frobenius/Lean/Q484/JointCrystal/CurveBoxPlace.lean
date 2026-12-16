import Q484.JointCrystal.CurveBoxSection
import Q484.JointCrystal.CurveBoxPureChange

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.Upper
noncomputable section
set_option maxHeartbeats 2500000

theorem curveBoxPlace {I E A D Y L : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A]
    [AddCommGroup D] [AddCommGroup Y] [Field L] (N : ℕ) [NeZero N]
    (P Q R : E) (hQ : N • Q = P) (hR : N • R = P)
    (b : killedBy N E ≃+ TorsionCoords I N)
    (i : (PairIndex I → Additive Lˣ) →+ E) (p : E →+ (I → A))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (r : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (s : killedBy N (I → A) →+ killedBy N E)
    (hs : ∀ y, torsionProjection N p (s y) = y)
    (β₀ : killedBy N D ≃+ ZMod N × ZMod N) (β : killedBy N A ≃+ ZMod N × ZMod N)
    (t₀ : killedBy N D ≃+ killedBy N Y) (t : killedBy N A ≃+ killedBy N Y)
    (δ : killedBy N Y ≃+ ZMod N × ZMod N) :
    ∃ u : CoordinateAut (Col I (PairIndex I)) N,
      ∀ x, let a := columnSplit I N x
      let y := splitPureCopies I (ZMod N) (u x)
      let w := (columnBasis N P Q hQ b).symm a.1
      y.1.1 = a.1.1 ∧
      (markedCoordinates N P R hR w).2 =
        s ((coordinateKilledBy N I (t.trans δ)).symm y.1.2.1) +
        torsionProjection N i ((coordinateKilledBy N (PairIndex I) r).symm y.1.2.2) ∧
      ∀ j, δ.symm (y.2.1 0 j, y.2.1 1 j) = t₀ (β₀.symm (a.2.1 0 j,a.2.1 1 j)) ∧
        δ.symm (y.2.2 0 j,y.2.2 1 j) = t (β.symm (a.2.2 0 j,a.2.2 1 j)) := by
  obtain ⟨c,_,_,_,hc⟩ := curveBoxSection N i p hi hex (t.trans δ) r s hs
  obtain ⟨v,hv⟩ := curveBoxPureChange β₀ β t₀ t δ
  refine ⟨curveBoxAuxRelabel N P Q R hQ hR b c v, ?_⟩
  intro x a y w
  have he : y = (columnBasis N P R hR c w, v a.2) :=
    (curveBoxAuxSplit I N).apply_symm_apply _
  refine ⟨curveBoxAuxRelabel_scalar N P Q R hQ hR b c v x, ?_, ?_⟩
  · rw [he]
    exact (c.symm_apply_apply (markedCoordinates N P R hR w).2).symm.trans
      (hc (c (markedCoordinates N P R hR w).2))
  · rw [he]
    exact hv a.2

end
end Q484.JointCrystal

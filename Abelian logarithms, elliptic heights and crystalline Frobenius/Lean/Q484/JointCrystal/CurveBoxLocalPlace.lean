import Q484.JointCrystal.CurveBoxPlace
import Q484.JointCrystal.CurveBoxPlaceDescent

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.Upper
noncomputable section
set_option maxHeartbeats 2600000

theorem curveBoxLocalPlace {I E E' A D Y L : Type} [LinearOrder I] [Fintype I]
    [AddCommGroup E] [AddCommGroup E'] [AddCommGroup A]
    [AddCommGroup D] [AddCommGroup Y] [Field L] (N : ℕ) [NeZero N]
    (P Q : E) (hQ : N • Q = P) (j : E →+ E') (hj : Function.Injective j)
    (R' : E') (hR' : N • R' = j P)
    (b : killedBy N E ≃+ TorsionCoords I N)
    (i : (PairIndex I → Additive Lˣ) →+ E') (p : E' →+ (I → A))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (r : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (s : killedBy N (I → A) →+ killedBy N E')
    (hs : ∀ y, torsionProjection N p (s y) = y)
    (β₀ : killedBy N D ≃+ ZMod N × ZMod N) (β : killedBy N A ≃+ ZMod N × ZMod N)
    (t₀ : killedBy N D ≃+ killedBy N Y) (t : killedBy N A ≃+ killedBy N Y)
    (δ : killedBy N Y ≃+ ZMod N × ZMod N) :
    ∃ u : CoordinateAut (Col I (PairIndex I)) N,
      ∀ x, let a := columnSplit I N x
      let y := splitPureCopies I (ZMod N) (u x)
      y.1.1 = a.1.1 ∧
      j ((b.symm a.1.2).val + a.1.1.val • Q) =
        (s ((coordinateKilledBy N I (t.trans δ)).symm y.1.2.1)).val +
        i ((coordinateKilledBy N (PairIndex I) r).symm y.1.2.2).val + a.1.1.val • R' ∧
      ∀ k, δ.symm (y.2.1 0 k, y.2.1 1 k) = t₀ (β₀.symm (a.2.1 0 k,a.2.1 1 k)) ∧
        δ.symm (y.2.2 0 k,y.2.2 1 k) = t (β.symm (a.2.2 0 k,a.2.2 1 k)) := by
  classical
  obtain ⟨c,_,_,_,hc⟩ := curveBoxSection N i p hi hex (t.trans δ) r s hs
  have onto := curveBoxPlaceOnto N j hj b c
  obtain ⟨R,hR,hjR⟩ := curveBoxDivisionDescent N j hj onto P Q hQ R' hR'
  let e := AddEquiv.ofBijective (torsionProjection N j)
    ⟨fun _ _ h => Subtype.ext (hj (congrArg Subtype.val h)), onto⟩
  obtain ⟨v,hv⟩ := curveBoxPureChange β₀ β t₀ t δ
  refine ⟨curveBoxAuxRelabel N P Q R hQ hR b (e.trans c) v, ?_⟩
  intro x a y
  let d : killedBy N E := ⟨Q-R, by change N • (Q-R) = 0; rw [smul_sub,hQ,hR,sub_self]⟩
  have he : y = ((a.1.1, c (e (b.symm a.1.2)) + a.1.1 • c (e d)), v a.2) :=
    curveBoxAuxRelabel_spec N P Q R hQ hR b (e.trans c) v x
  refine ⟨by rw [he], ?_, ?_⟩
  · have hy : c.symm y.1.2 = e (b.symm a.1.2 + a.1.1.val • d) := by
      apply c.injective
      rw [c.apply_symm_apply, he, map_add, map_nsmul, map_add, map_nsmul]
      rw [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_zmod_val]
    have hz := congrArg Subtype.val (hy.symm.trans (hc y.1.2))
    change j ((b.symm a.1.2).val + a.1.1.val • (Q-R)) = (s ((coordinateKilledBy N I (t.trans δ)).symm y.1.2.1)).val + i ((coordinateKilledBy N (PairIndex I) r).symm y.1.2.2).val at hz
    rw [← hjR, ← hz, ← map_nsmul, ← map_add, smul_sub]
    congr 1
    abel
  · rw [he]
    exact hv a.2

end
end Q484.JointCrystal



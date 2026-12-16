import Q484.JointCrystal.CurveBoxChartRegister
import Q484.Height.PureTorsion

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Upper
noncomputable section

variable {I : Type} [LinearOrder I] [Fintype I] {d N : ℕ} [NeZero N]
    (h : Fin d ≃ Col I (PairIndex I))
    {A Y : Type} [AddCommGroup A] [AddCommGroup Y]
    (t : killedBy N A ≃+ killedBy N Y)
    (δ : killedBy N Y ≃+ ZMod N × ZMod N)

theorem curveBoxAuxKeep_place (u : CoordinateAut (Col I (PairIndex I)) N)
    (x : Fin d → ZMod N) :
    let y := splitPureCopies I (ZMod N) (u (x ∘ h.symm))
    curveBoxAuxKeep h ((u (x ∘ h.symm)) ∘ h) ↔
      (∀ i, ((coordinateKilledBy N I (t.trans δ)).symm y.1.2.1).val i ≠ 0) ∧
      (∀ j, (δ.symm (y.2.1 0 j, y.2.1 1 j)).val ≠ 0) ∧
      (∀ j, (δ.symm (y.2.2 0 j, y.2.2 1 j)).val ≠ 0) := by
  intro y
  let z := u (x ∘ h.symm)
  have he (b : CurveBoxBlock I) :
      curveBoxPair h b (z ∘ h) = fun a => z (curveBoxColumn b a) := by
    funext a
    simp only [curveBoxPair,Function.comp_apply,Equiv.apply_symm_apply]
  have hn (b : CurveBoxBlock I) {E : Type} [AddCommGroup E]
      (β : killedBy N E ≃+ ZMod N × ZMod N) :
      curveBoxPair h b (z ∘ h) ≠ 0 ↔
        (β.symm (z (curveBoxColumn b 0),z (curveBoxColumn b 1))).val ≠ 0 := by
    rw [he]
    exact (not_congr (curveBoxTorsion_zero β (fun a => z (curveBoxColumn b a)))).symm
  constructor
  · intro hx
    exact ⟨fun i => (hn (.inl i) (t.trans δ)).mp (hx _),
      fun j => (hn (.inr (.inr j)) δ).mp (hx _),
      fun j => (hn (.inr (.inl j)) δ).mp (hx _)⟩
  · rintro ⟨hl,hf,hm⟩ (i | (j | j))
    · exact (hn (.inl i) (t.trans δ)).mpr (hl i)
    · exact (hn (.inr (.inl j)) δ).mpr (hm j)
    · exact (hn (.inr (.inr j)) δ).mpr (hf j)

end
end Q484.JointCrystal

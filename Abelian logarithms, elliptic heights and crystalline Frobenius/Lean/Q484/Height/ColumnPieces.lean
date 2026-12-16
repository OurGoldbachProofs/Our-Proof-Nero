import Q484.Height.ColumnReduction

namespace Q484.Height

variable {I E A B T : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A]
  [AddCommGroup B] [AddCommGroup T] {N p : ℕ}

theorem column_pieces (h : p ∣ N) (j : E →+ A) (i : T →+ A) (π : A →+ B)
    (b : killedBy N E ≃+ TorsionCoords I N) (d : killedBy p A ≃+ TorsionCoords I p)
    (aN : killedBy N B ≃+ (I → ZMod N × ZMod N))
    (ap : killedBy p B ≃+ (I → ZMod p × ZMod p))
    (tN : killedBy N T ≃+ (PairIndex I → ZMod N))
    (tp : killedBy p T ≃+ (PairIndex I → ZMod p))
    (hN : ∀ z, (b z).1 = aN (torsionProjection N π (torsionProjection N j z)))
    (hp : ∀ z, (d z).1 = ap (torsionProjection p π z))
    (kN : ∀ z w, torsionProjection N j z = torsionProjection N i w → (b z).2 = tN w)
    (kp : ∀ w, (d (torsionProjection p i w)).2 = tp w)
    (exactness : ∀ z, torsionProjection N π z = 0 → ∃ w, torsionProjection N i w = z)
    (ab : ∀ z y, (N/p) • (z : killedBy N B).val = (y : killedBy p B).val →
      ap y = fun k => (ZMod.castHom h (ZMod p) ((aN z k).1), ZMod.castHom h (ZMod p) ((aN z k).2)))
    (tor : ∀ z y, (N/p) • (z : killedBy N T).val = (y : killedBy p T).val →
      tp y = fun a => ZMod.castHom h (ZMod p) (tN z a)) :
    (∀ z, (d (columnTorsion h j z)).1 =
      fun k => (ZMod.castHom h (ZMod p) ((b z).1 k).1, ZMod.castHom h (ZMod p) ((b z).1 k).2)) ∧
    (∀ z, (b z).1 = 0 → (d (columnTorsion h j z)).2 =
      fun a => ZMod.castHom h (ZMod p) ((b z).2 a)) := by
  constructor
  · intro z
    rw [hp,hN]
    apply ab
    exact (map_nsmul π (N/p) (j z.val)).symm
  · intro z hz
    rw [hN,map_eq_zero_iff aN aN.injective] at hz
    obtain ⟨w,hw⟩ := exactness _ hz
    let y := columnTorsion h (AddMonoidHom.id T) w
    have he : columnTorsion h j z = torsionProjection p i y := by
      apply Subtype.ext
      change (N/p) • j z.val = i ((N/p) • w.val)
      rw [map_nsmul,show j z.val = i w.val from congrArg Subtype.val hw.symm]
    rw [he,kp,kN z w hw.symm]
    exact tor w y rfl

end Q484.Height

import Q484.Height.MarkedKummer
import Q484.Height.CentralShear

namespace Q484.Height

variable {E I : Type} [AddCommGroup E] [LinearOrder I] (N : ℕ) [Fact N.Prime]
  (P Q Q' : E) (hQ : N • Q = P) (hQ' : N • Q' = P)
  (b b' : killedBy N E ≃+ TorsionCoords I N)

theorem torsionBasis_shear
    (torus : ∀ t, (b t).1 = 0 → (b' t).2 = (b t).2) :
    ∃ L : (I → ZMod N × ZMod N) →ₗ[ZMod N] (PairIndex I → ZMod N),
      ∀ t, (b' t).2 = (b t).2 + L (b t).1 := by
  let f : (I → ZMod N × ZMod N) →+ (PairIndex I → ZMod N) :=
    { toFun := fun v => (b' (b.symm (v, 0))).2
      map_zero' := by
        rw [show ((0, 0) : TorsionCoords I N) = 0 from rfl, map_zero, map_zero]
        rfl
      map_add' := by
        intro v w
        rw [show ((v + w, 0) : TorsionCoords I N) = (v, 0) + (w, 0) by simp,
          map_add, map_add]
        rfl }
  refine ⟨f.toZModLinearMap N, fun t => ?_⟩
  let u := b.symm ((b t).1, 0)
  have hu : b u = ((b t).1, 0) := b.apply_symm_apply _
  have h := torus (t - u) (by rw [map_sub, hu, Prod.fst_sub, sub_self])
  rw [map_sub, map_sub, hu, Prod.snd_sub, Prod.snd_sub, sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

theorem mOneBasis_shear (base : ∀ t, (b' t).1 = (b t).1)
    (torus : ∀ t, (b t).1 = 0 → (b' t).2 = (b t).2) :
    ∃ a L b0, ∀ y, mOneBasis N P Q' hQ' b' y =
      centralShear a L b0 (mOneBasis N P Q hQ b y) := by
  obtain ⟨L, hL⟩ := torsionBasis_shear N b b' torus
  let d : killedBy N E := ⟨Q - Q', by
    change N • (Q - Q') = 0
    rw [smul_sub, hQ, hQ', sub_self]⟩
  refine ⟨(b' d).1, L, (b' d).2, fun y => ?_⟩
  refine Quotient.inductionOn y ?_
  intro r
  let t := (markedRepCoordinates N P Q hQ r).2
  have ht : (markedRepCoordinates N P Q' hQ' r).2 = t + r.1 • d := by
    apply Subtype.ext
    change r.2.val - r.1 • Q' = r.2.val - r.1 • Q + r.1 • (Q - Q')
    rw [smul_sub]
    abel
  change ((r.1 : ZMod N), b' (markedRepCoordinates N P Q' hQ' r).2) =
    centralShear (b' d).1 L (b' d).2 ((r.1 : ZMod N), b t)
  rw [ht, map_add, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod N)]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (b' t).1 + (r.1 : ZMod N) • (b' d).1 = (b t).1 + (r.1 : ZMod N) • (b' d).1
    rw [base t]
  · change (b' t).2 + (r.1 : ZMod N) • (b' d).2 =
      (b t).2 + L (b t).1 + (r.1 : ZMod N) • (b' d).2
    rw [hL t]

end Q484.Height

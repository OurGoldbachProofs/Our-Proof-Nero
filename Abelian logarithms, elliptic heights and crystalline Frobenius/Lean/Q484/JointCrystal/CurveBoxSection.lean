import Q484.Height.PureTorsion
import Q484.Height.MarkedKummer

namespace Q484.JointCrystal
open Q484.Height
set_option maxHeartbeats 1200000

variable {I E A L : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A] [Field L]

theorem curveBoxSection (N : ℕ)
    (i : (PairIndex I → Additive Lˣ) →+ E) (p : E →+ (I → A))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (b : killedBy N A ≃+ (ZMod N × ZMod N))
    (r : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (s : killedBy N (I → A) →+ killedBy N E)
    (hs : ∀ y, torsionProjection N p (s y) = y) :
    ∃ c : killedBy N E ≃+ TorsionCoords I N,
      (∀ y, (c y).1 = coordinateKilledBy N I b (torsionProjection N p y)) ∧
      (∀ y, c (s y) = (coordinateKilledBy N I b y,0)) ∧
      (∀ z, c (torsionProjection N i z) = (0,coordinateKilledBy N (PairIndex I) r z)) ∧
      ∀ x, c.symm x = s ((coordinateKilledBy N I b).symm x.1) +
        torsionProjection N i ((coordinateKilledBy N (PairIndex I) r).symm x.2) := by
  let a := coordinateKilledBy N I b
  let t := coordinateKilledBy N (PairIndex I) r
  let f : TorsionCoords I N →+ killedBy N E :=
    { toFun := fun x => s (a.symm x.1) + torsionProjection N i (t.symm x.2)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,map_add]
        abel }
  have proj (x) : torsionProjection N p (f x) = a.symm x.1 := by
    change torsionProjection N p (s (a.symm x.1) + torsionProjection N i (t.symm x.2)) = _
    rw [map_add,hs]
    have hz (z : killedBy N (PairIndex I → Additive Lˣ)) :
        torsionProjection N p (torsionProjection N i z) = 0 :=
      Subtype.ext ((hex _).mpr ⟨z.val,rfl⟩)
    rw [hz,add_zero]
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,z⟩ ⟨y,w⟩ h
      have hxy : x = y := a.symm.injective
        ((proj _).symm.trans ((congrArg (torsionProjection N p) h).trans (proj _)))
      subst y
      change s (a.symm x) + torsionProjection N i (t.symm z) =
        s (a.symm x) + torsionProjection N i (t.symm w) at h
      have hzw : z = w := t.symm.injective (Subtype.ext (hi
        (congrArg Subtype.val (add_left_cancel h))))
      rw [hzw]
    · intro y
      let u := torsionProjection N p y
      have hz : torsionProjection N p (y - s u) = 0 := by rw [map_sub,hs]; exact sub_self u
      obtain ⟨z,he⟩ := (hex (y - s u).val).mp (congrArg Subtype.val hz)
      have ht : N • z = 0 := by
        apply hi
        rw [map_nsmul,he,map_zero]
        exact (y - s u).property
      let v : killedBy N (PairIndex I → Additive Lˣ) := ⟨z,ht⟩
      have hv : torsionProjection N i v = y - s u := Subtype.ext he
      refine ⟨(a u,t v),?_⟩
      change s (a.symm (a u)) + torsionProjection N i (t.symm (t v)) = y
      rw [a.symm_apply_apply,t.symm_apply_apply,hv]
      abel
  let e := AddEquiv.ofBijective f bij
  refine ⟨e.symm,?_,?_,?_,fun _ => rfl⟩
  · intro y
    have h : torsionProjection N p (e (e.symm y)) = a.symm (e.symm y).1 := proj _
    rw [e.apply_symm_apply] at h
    change (e.symm y).1 = a _
    rw [h,a.apply_symm_apply]
  · intro y
    apply e.injective
    rw [e.apply_symm_apply]
    change s y = s (a.symm (a y)) + torsionProjection N i (t.symm 0)
    rw [a.symm_apply_apply,map_zero,map_zero,add_zero]
  · intro z
    apply e.injective
    rw [e.apply_symm_apply]
    change torsionProjection N i z = s (a.symm 0) + torsionProjection N i (t.symm (t z))
    rw [t.symm_apply_apply,map_zero,map_zero,zero_add]

end Q484.JointCrystal

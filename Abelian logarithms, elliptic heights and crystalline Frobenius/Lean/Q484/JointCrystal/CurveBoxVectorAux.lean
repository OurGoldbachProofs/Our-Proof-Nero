import Q484.JointCrystal.CurveBoxPrimeUnion
import Q484.Crystal.TraceSlopeOutside
import Q484.Crystal.TraceSlopeOrbit

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal

variable {A : Type*} [AddCommGroup A]

theorem curveBoxVectorAux [Infinite A] (a : A) (ha : ∃ N : ℕ, 0 < N ∧ N • a = 0) :
    ∃ b : A, ∀ i : ℕ, b+i•a ≠ 0 ∧ b+i•a ≠ a ∧ b+i•a ≠ -a := by
  obtain ⟨N,hn,h⟩ := ha
  have pos := Nat.pos_of_dvd_of_pos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h) hn
  let : Finite (AddSubgroup.zmultiples a) := Nat.finite_of_card_ne_zero
    ((Nat.card_zmultiples a).trans_ne pos.ne')
  have ex : ∃ b : A, b ∉ AddSubgroup.zmultiples a := by
    by_contra! hh
    let : Finite A := Finite.of_injective
      (fun x : A => (⟨x,hh x⟩ : AddSubgroup.zmultiples a))
      (fun _ _ e => congrArg Subtype.val e)
    exact not_finite A
  obtain ⟨b,hb⟩ := ex
  refine ⟨b,fun i => ?_⟩
  obtain ⟨z,u,v,_⟩ := trace_slope_orbit_outside h hb i
  exact ⟨z,u,v⟩

theorem curveBoxPrimeAux (p : ℕ)
    (basis : ∀ N : ℕ, 0 < N → N.Coprime p → killedBy N A ≃+ ZMod N × ZMod N)
    (a : curveBoxPrimeUnion p A) (ha : a ≠ 0) :
    ∃ b : curveBoxPrimeUnion p A, ∀ i : ℕ, b+i•a ≠ 0 ∧ b+i•a ≠ a ∧ b+i•a ≠ -a := by
  obtain ⟨N,hn,hp,h⟩ := a.property
  let : NeZero N := ⟨hn.ne'⟩
  have card : Nat.card (killedBy N A) = N^2 := by
    rw [Nat.card_congr (basis N hn hp).toEquiv,Nat.card_prod,Nat.card_eq_fintype_card,
      ZMod.card,pow_two]
  obtain ⟨b,hb,out⟩ := trace_slope_outside (G := A) (N := N) card a.val h
    (fun e => ha (Subtype.ext e)) hn
  let u : curveBoxPrimeUnion p A := ⟨b,N,hn,hp,hb⟩
  have outside : u ∉ AddSubgroup.zmultiples a := by
    intro hu
    obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
    apply out
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨m,?_⟩
    have e := congrArg (curveBoxPrimeUnion p A).subtype hm
    rw [map_zsmul] at e
    exact e
  refine ⟨u,fun i => ?_⟩
  obtain ⟨z,x,y,_⟩ := trace_slope_orbit_outside (show N • a = 0 from Subtype.ext h) outside i
  exact ⟨z,x,y⟩

end Q484.JointCrystal



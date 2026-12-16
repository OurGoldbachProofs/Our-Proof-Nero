import Q484.Crystal.TraceChangeResidue

namespace Q484.Crystal
open WeierstrassCurve Filter

theorem trace_residue_coords {B L k : Type*} [CommRing B] [Field L] [Field k]
    (i : B →+* L) (r : B →+* k) (E : WeierstrassCurve L) (U : WeierstrassCurve k)
    (red : E.toAffine.Point → U.toAffine.Point) (hr : TracePointResidue i r E U red)
    (x : E.toAffine.Point) (hx : red x ≠ 0) :
    ∃ S : Bool → B, i ∘ S = affineCoords E.toAffine x ∧
      r ∘ S = affineCoords U.toAffine (red x) := by
  cases x with
  | zero => exact (hx hr.origin).elim
  | some x y h =>
    obtain ⟨a,b,rfl,rfl⟩ := not_not.mp (fun e => hx (hr.nonintegral x y h e))
    obtain ⟨_,he⟩ := hr.integral a b h
    refine ⟨fun j => if j then b else a,?_,?_⟩
    · funext j; cases j <;> rfl
    · rw [he]
      funext j; cases j <;> rfl

theorem trace_cofinite_specialize {G H : Type*} (red : G → H) {p : G → Prop}
    (h : ∀ᶠ x in cofinite, p x) :
    ∀ᶠ t in cofinite, ∀ x, red x = t → p x := by
  filter_upwards [((eventually_cofinite.mp h).image red).eventually_cofinite_notMem] with t ht
  intro x hx
  by_contra hn
  exact ht ⟨x,hn,hx⟩

end Q484.Crystal

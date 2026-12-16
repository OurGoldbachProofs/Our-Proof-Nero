import Q484.Crystal.TraceChangeResidue

namespace Q484.Crystal
open MvPolynomial WeierstrassCurve.Affine

variable {B L k : Type*} [CommRing B] [Field L] [Field k]
    (i : B →+* L) (r : B →+* k) [IsLocalHom r]

private theorem trace_fraction_map (a b t : B) (hb : IsUnit b) (ht : t*b = a) :
    i t = i a / i b := by
  apply (eq_div_iff (hb.map i).ne_zero).mpr
  rw [← map_mul,ht]

theorem trace_residue_fraction (S : Bool → B) (P Q : MvPolynomial Bool B)
    (hQ : eval₂ r (r ∘ S) Q ≠ 0) :
    ∃ t : B, i t = eval₂ i (i ∘ S) P / eval₂ i (i ∘ S) Q ∧
      r t = eval₂ r (r ∘ S) P / eval₂ r (r ∘ S) Q := by
  rw [← eval₂_comp] at hQ
  have hu : IsUnit (eval S Q) := isUnit_of_map_unit r _ (isUnit_iff_ne_zero.mpr hQ)
  let t := eval S P * (↑(hu.unit⁻¹) : B)
  have ht : t * eval S Q = eval S P := by
    have e : (↑(hu.unit⁻¹) : B) * eval S Q = 1 :=
      (congrArg (fun z : B => (↑(hu.unit⁻¹) : B) * z) hu.unit_spec.symm).trans
        (Units.inv_mul hu.unit)
    unfold t
    rw [mul_assoc,e,mul_one]
  refine ⟨t,?_,?_⟩
  · simpa only [eval₂_comp] using trace_fraction_map i _ _ t hu ht
  · simpa only [eval₂_comp] using trace_fraction_map r _ _ t hu ht

variable {V : WeierstrassCurve L} {D : WeierstrassCurve k}
    {red : V.toAffine.Point → D.toAffine.Point}

theorem trace_residue_fractions (hr : TracePointResidue i r V D red)
    (S : Bool → B) (P Q : Bool → MvPolynomial Bool B)
    (hQ : ∀ b, eval₂ r (r ∘ S) (Q b) ≠ 0)
    (T : V.toAffine.Point) (hT : T ≠ 0)
    (formula : ∀ b, affineCoords V.toAffine T b =
      eval₂ i (i ∘ S) (P b) / eval₂ i (i ∘ S) (Q b)) :
    red T ≠ 0 ∧ ∀ b, affineCoords D.toAffine (red T) b =
      eval₂ r (r ∘ S) (P b) / eval₂ r (r ∘ S) (Q b) := by
  cases T with
  | zero => exact (hT rfl).elim
  | some x y h =>
    obtain ⟨a,ha,ea⟩ := trace_residue_fraction i r S (P false) (Q false) (hQ false)
    obtain ⟨b,hb,eb⟩ := trace_residue_fraction i r S (P true) (Q true) (hQ true)
    have ex : i a = x := ha.trans (formula false).symm
    have ey : i b = y := hb.trans (formula true).symm
    subst x
    subst y
    obtain ⟨hd,e⟩ := hr.integral a b h
    rw [e]
    refine ⟨Point.some_ne_zero _,?_⟩
    intro j
    cases j
    · exact ea
    · exact eb

end Q484.Crystal

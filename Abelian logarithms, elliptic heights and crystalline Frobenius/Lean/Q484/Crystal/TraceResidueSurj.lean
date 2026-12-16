import Q484.Crystal.TraceChangeResidue

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine

variable {B L k : Type*} [CommRing B] [Field L] [Field k]
    (i : B →+* L) (r : B →+* k)

theorem trace_quadratic_residue_lift
    (root : ∀ a b : B, ∃ x : B, x^2 + a*x + b = 0)
    (a b : B) (y : k) (hy : y^2 + r a*y + r b = 0) :
    ∃ t : B, t^2 + a*t + b = 0 ∧ r t = y := by
  obtain ⟨z,hz⟩ := root a b
  have he := congrArg r hz
  simp only [map_add,map_mul,map_pow,map_zero] at he
  have hf : (r z-y)*(r z+y+r a) = 0 := by linear_combination he - hy
  rcases mul_eq_zero.mp hf with h|h
  · exact ⟨z,hz,sub_eq_zero.mp h⟩
  · refine ⟨-a-z, ?_, ?_⟩
    · linear_combination hz
    · rw [map_sub,map_neg]
      linear_combination -h

theorem TracePointResidue.surjective {W : WeierstrassCurve L} {D : WeierstrassCurve k}
    {red : W.toAffine.Point → D.toAffine.Point} (hw : TracePointResidue i r W D red)
    [W.IsElliptic] (E : WeierstrassCurve B) (hW : W = E.map i) (hD : D = E.map r)
    (hr : Function.Surjective r) (root : ∀ a b : B, ∃ x : B, x^2 + a*x + b = 0) :
    Function.Surjective red := by
  subst W D
  intro P
  cases P with
  | zero => exact ⟨.zero,hw.origin⟩
  | some x y hp =>
    obtain ⟨a,rfl⟩ := hr x
    have h := hp.1
    rw [equation_iff] at h
    simp only [WeierstrassCurve.map] at h
    obtain ⟨t,ht,et⟩ := trace_quadratic_residue_lift r root (E.a₁*a+E.a₃)
      (-(a^3+E.a₂*a^2+E.a₄*a+E.a₆)) y (by
        simp only [map_add,map_mul,map_neg,map_pow]
        linear_combination h)
    have hn : (E.map i).toAffine.Nonsingular (i a) (i t) := by
      apply equation_iff_nonsingular.mp
      rw [equation_iff]
      have he := congrArg i ht
      simp only [map_add,map_mul,map_neg,map_pow,map_zero] at he
      simp only [WeierstrassCurve.map]
      linear_combination he
    obtain ⟨hd,ed⟩ := hw.integral a t hn
    subst y
    exact ⟨.some _ _ hn,ed⟩

end Q484.Crystal

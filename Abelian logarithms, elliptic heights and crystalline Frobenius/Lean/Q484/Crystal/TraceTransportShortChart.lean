import Q484.Crystal.TraceTransportFrobComposePoints
import Q484.Crystal.TraceTransportShortEquation

namespace Q484.Crystal
open WeierstrassCurve
variable {S : Type*} [CommRing S] [Algebra ℚ S]
set_option maxHeartbeats 3500000

private theorem trace_short_long_iff {U : Type*} [CommRing U] (ι : S →+* U)
    (W : WeierstrassCurve.Affine S) (c A B : S)
    (hc : 12*c = W.b₂) (ha : A = 12*c^2-2*W.b₄) (hb : B = 4*c^3-A*c-W.b₆)
    (x y : U) :
    (W.map ι).Equation x y ↔
      (2*y+ι W.a₁*x+ι W.a₃)^2 = 4*(x+ι c)^3-ι A*(x+ι c)-ι B := by
  have hu : IsUnit (4 : U) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℚ) ≠ 0)).map ((ι).comp (algebraMap ℚ S))
  have e := congrArg ι hc
  rw [Affine.equation_iff', hb, ha, ← hu.mul_right_eq_zero]
  conv_rhs => rw [← sub_eq_zero]
  simp only [Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, b₂, b₄, b₆,
    map_add, map_sub, map_mul, map_ofNat, map_pow] at e ⊢
  constructor
  · intro eq
    linear_combination eq - x^2 * e
  · intro eq
    linear_combination eq + x^2 * e

theorem trace_transport_short_chart (ε : S) (hε : ε^2 = 0)
    (E W : WeierstrassCurve.Affine S)
    (hEW : E.map (Ideal.Quotient.mk (Ideal.span {ε})) =
      W.map (Ideal.Quotient.mk (Ideal.span {ε})))
    (c c' A B A' B' α β t : S)
    (hc : 12*c = E.b₂) (hc' : 12*c' = W.b₂)
    (ha : A = 12*c^2-2*E.b₄) (hb : B = 4*c^3-A*c-E.b₆)
    (ha' : A' = 12*c'^2-2*W.b₄) (hb' : B' = 4*c'^3-A'*c'-W.b₆)
    (hα : α ∈ Ideal.span {ε}) (hβ : β ∈ Ideal.span {ε}) (ht : t ∈ Ideal.span {ε})
    (h : 3*t = A*β) (hA : A'-A = -4*α*A-6*β*B) (hB : B'-B = -6*α*B-A*t) :
    let ι := algebraMap S E.CoordinateRing
    let ι' := algebraMap S W.CoordinateRing
    let X := traceFrobX E + ι c
    let Y := 2*traceFrobY E + ι E.a₁*traceFrobX E + ι E.a₃
    ∃ i : TraceFrobU (Ideal.span {ε}) E W 1, ∀ f : W.CoordinateRing →ₐ[S] E.CoordinateRing,
      f (traceFrobX W) = i.val.1 → f (traceFrobY W) = i.val.2 →
      f (traceFrobX W + ι' c') = X-2*ι β*X^2-2*ι α*X+ι t ∧
      f (2*traceFrobY W + ι' W.a₁*traceFrobX W + ι' W.a₃) = (1-3*ι α-3*ι β*X)*Y := by
  intro ι ι' X Y
  let I : Ideal S := Ideal.span {ε}
  let J := I.map ι
  let π := Ideal.Quotient.mk J
  have nil : J^2 = ⊥ := by
    unfold J I
    rw [← Ideal.map_pow, Ideal.span_singleton_pow, hε, Ideal.span_singleton_eq_bot.mpr rfl,
      Ideal.map_bot]
  have hy : Y^2 = 4*X^3-ι A*X-ι B :=
    (trace_short_long_iff ι E c A B hc ha hb _ _).mp (trace_transport_frob_basis_affine E)
  let X' := X-2*ι β*X^2-2*ι α*X+ι t
  let Y' := (1-3*ι α-3*ι β*X)*Y
  have eq : Y'^2 = 4*X'^3-ι A'*X'-ι B' := by
    exact trace_transport_short_equation J nil (ι A) (ι B) (ι A') (ι B') (ι α) (ι β) (ι t) X Y
      (Ideal.mem_map_of_mem ι hα) (Ideal.mem_map_of_mem ι hβ) (Ideal.mem_map_of_mem ι ht)
      (by simpa only [map_mul, map_ofNat] using congrArg ι h)
      (by simpa only [map_mul, map_ofNat, map_sub, map_neg] using congrArg ι hA)
      (by simpa only [map_mul, map_ofNat, map_sub, map_neg] using congrArg ι hB) hy
  have two : IsUnit (2 : E.CoordinateRing) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map (ι.comp (algebraMap ℚ S))
  obtain ⟨d, hd⟩ := two.exists_right_inv
  let u := X'-ι c'
  let v := d*(Y'-ι W.a₁*u-ι W.a₃)
  have hu : u + ι c' = X' := sub_add_cancel _ _
  have hv : 2*v + ι W.a₁*u + ι W.a₃ = Y' := by
    unfold v
    rw [← mul_assoc, hd, one_mul]
    ring
  have hw : (W.map ι).Equation u v := by
    rw [trace_short_long_iff ι W c' A' B' hc' ha' hb', hu, hv]
    exact eq
  have red {s t : S} (hs : Ideal.Quotient.mk I s = Ideal.Quotient.mk I t) :
      π (ι s) = π (ι t) := by
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    exact Ideal.mem_map_of_mem ι (Ideal.Quotient.eq.mp hs)
  have rz {s : S} (hs : s ∈ I) : π (ι s) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem ι hs)
  have rc : π (ι c') = π (ι c) := by
    apply red
    have unit : IsUnit (12 : S ⧸ I) := by
      simpa only [map_ofNat] using
        (isUnit_iff_ne_zero.mpr (by norm_num : (12 : ℚ) ≠ 0)).map
          ((Ideal.Quotient.mk I).comp (algebraMap ℚ S))
    apply unit.mul_left_cancel
    have he : Ideal.Quotient.mk I W.b₂ = Ideal.Quotient.mk I E.b₂ := by
      simpa only [Affine.map, map_b₂] using
        congrArg (fun V : WeierstrassCurve.Affine (S ⧸ I) => V.b₂) hEW.symm
    rw [← hc', ← hc] at he
    simpa only [map_mul, map_ofNat] using he
  have ra : π (ι W.a₁) = π (ι E.a₁) :=
    red (congrArg (fun V : WeierstrassCurve.Affine (S ⧸ I) => V.a₁) hEW.symm)
  have rb : π (ι W.a₃) = π (ι E.a₃) :=
    red (congrArg (fun V : WeierstrassCurve.Affine (S ⧸ I) => V.a₃) hEW.symm)
  have ru : π u = π (traceFrobX E) := by
    simp only [u, X', X, map_sub, map_add, map_mul, rz hα, rz hβ, rz ht, rc,
      mul_zero, zero_mul, sub_zero, add_zero, add_sub_cancel_right]
  have rv : π v = π (traceFrobY E) := by
    have ev := congrArg π hv
    simp only [Y', Y, map_sub, map_add, map_mul, map_one, rz hα, rz hβ,
      mul_zero, zero_mul, sub_zero, one_mul, ra, rb, ru] at ev
    exact (two.map π).mul_left_cancel (add_right_cancel (add_right_cancel ev))
  refine ⟨⟨(u,v), hw, ?_, ?_⟩, ?_⟩
  · rw [pow_one]
    exact ru
  · rw [pow_one]
    exact rv
  · intro f fx fy
    change f (traceFrobX W) = u at fx
    change f (traceFrobY W) = v at fy
    change f (traceFrobX W + algebraMap S W.CoordinateRing c') = X' ∧
      f (2*traceFrobY W + algebraMap S W.CoordinateRing W.a₁*traceFrobX W +
        algebraMap S W.CoordinateRing W.a₃) = Y'
    simp only [map_add, map_mul, map_ofNat, f.commutes, fx, fy]
    exact ⟨hu,hv⟩

end Q484.Crystal

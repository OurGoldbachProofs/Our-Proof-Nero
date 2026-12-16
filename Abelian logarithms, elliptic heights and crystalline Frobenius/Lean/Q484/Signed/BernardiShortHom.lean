import Q484.Signed.BernardiChartPoint

namespace Q484.Signed
open Q484.Height WeierstrassCurve.Affine

variable (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
    (K : Type*) [Field K] [CharZero K] [DecidableEq K]

private theorem short_cast (a : ℚ) : algebraMap ℚ K a = (a : K) := rfl

private def shiftedY (x y : ℚ) : ℚ := y + ((W.a₁ : ℚ)*x + W.a₃)/2

private theorem shifted_vertical (x y v : ℚ) :
    (shiftedY W x y : K) =
      ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.negY x (shiftedY W x v) ↔
      y = (W.map (Int.castRingHom ℚ)).negY x v := by
  simp only [negY, bernardiCurve, WeierstrassCurve.map, map_zero, zero_mul, sub_zero,
    ← Rat.cast_neg, Rat.cast_inj, Int.coe_castRingHom, shiftedY]
  constructor <;> intro h <;> linear_combination h

set_option maxHeartbeats 1400000 in
private theorem shifted_slope (x u y v : ℚ)
    (e₁ : (W.map (Int.castRingHom ℚ)).Equation x y)
    (e₂ : (W.map (Int.castRingHom ℚ)).Equation u v)
    (h : ¬(x = u ∧ y = (W.map (Int.castRingHom ℚ)).negY u v)) :
    ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.slope x u (shiftedY W x y)
      (shiftedY W u v) =
      (((W.map (Int.castRingHom ℚ)).slope x u y v + (W.a₁ : ℚ)/2 : ℚ) : K) := by
  by_cases hx : x = u
  · subst u
    have hy : y ≠ (W.map (Int.castRingHom ℚ)).negY x v := fun e => h ⟨rfl,e⟩
    have hk := mt (shifted_vertical W K x y v).mp hy
    rw [slope_of_Y_ne rfl hk, slope_of_Y_ne rfl hy]
    have ey := Y_eq_of_Y_ne e₁ e₂ rfl hy
    subst v
    have hd : (y : K) - (((W.map (Int.castRingHom ℚ)).negY x y : ℚ) : K) ≠ 0 :=
      sub_ne_zero.mpr (fun e => hy (Rat.cast_injective e))
    have he : (shiftedY W x y : K) -
        ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.negY x (shiftedY W x y) =
        (y : K) - (((W.map (Int.castRingHom ℚ)).negY x y : ℚ) : K) := by
      simp only [shiftedY,negY,bernardiCurve,WeierstrassCurve.map,Int.coe_castRingHom,map_zero]
      push_cast
      ring
    rw [he]
    simp only [Rat.cast_add,Rat.cast_div,Rat.cast_sub]
    field_simp
    simp only [shiftedY,negY,bernardiCurve,WeierstrassCurve.map,Int.coe_castRingHom,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄, short_cast]
    push_cast
    ring
  · have hu : (x : K) ≠ (u : K) := fun e => hx (Rat.cast_injective e)
    rw [slope_of_X_ne hu, slope_of_X_ne hx]
    push_cast
    simp only [shiftedY]
    push_cast
    field_simp
    ring

set_option maxHeartbeats 2200000 in
theorem bernardi_short_add (P Q : (W.map (Int.castRingHom ℚ)).Point) :
    bernardiShortPoint W hW K (P+Q) =
      bernardiShortPoint W hW K P + bernardiShortPoint W hW K Q := by
  cases P with
  | zero =>
    change bernardiShortPoint W hW K (0+Q) = 0 + _
    rw [zero_add,zero_add]
  | some x y hp =>
    cases Q with
    | zero =>
      change bernardiShortPoint W hW K (_+0) = _ + 0
      rw [add_zero,add_zero]
    | some u v hq =>
      by_cases h : x = u ∧ y = (W.map (Int.castRingHom ℚ)).negY u v
      · obtain ⟨rfl,hy⟩ := h
        rw [Point.add_of_Y_eq rfl hy]
        simp only [bernardiShortPoint]
        exact (Point.add_of_Y_eq rfl ((shifted_vertical W K _ _ _).mpr hy)).symm
      have hk : ¬((x : K) = (u : K) ∧ (shiftedY W x y : K) =
          ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.negY u (shiftedY W u v)) := by
        rintro ⟨hx,hy⟩
        have e : x = u := Rat.cast_injective hx
        subst u
        exact h ⟨rfl,(shifted_vertical W K _ _ _).mp hy⟩
      rw [Point.add_some h]
      simp only [bernardiShortPoint]
      unfold shiftedY at hk
      rw [Point.add_some hk,Point.some.injEq]
      have hs := shifted_slope W K x u y v hp.1 hq.1 h
      unfold shiftedY at hs
      rw [hs]
      simp only [addY,negAddY,negY,addX,bernardiCurve,WeierstrassCurve.map,Int.coe_castRingHom,
        WeierstrassCurve.b₂, short_cast]
      push_cast
      constructor <;> ring

theorem bernardi_short_nsmul (m : ℕ) (B : (W.map (Int.castRingHom ℚ)).Point) :
    bernardiShortPoint W hW K (m • B) = m • bernardiShortPoint W hW K B := by
  let f : (W.map (Int.castRingHom ℚ)).Point →+
      ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Point :=
    { toFun := bernardiShortPoint W hW K
      map_zero' := rfl
      map_add' := bernardi_short_add W hW K }
  exact map_nsmul f m B

end Q484.Signed


import Q484.JointCrystal.CurveBoxShiftMultiplier
import Q484.JointCrystal.CurveBoxShiftSeparation
import Q484.JointCrystal.CurveBoxShiftLift

namespace Q484.JointCrystal.CurveBoxShiftData
open Q484.Crystal Q484.Signed Q484.HeightGrid PowerSeries
set_option maxHeartbeats 3800000

theorem factorLaw {K V A L J : Type} [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [DecidableEq K] [AddCommGroup V]
    [AddCommGroup A] [AddCommGroup L] {D : CurveBoxShort K V}
    (C₀ : CurveBoxShiftData D A L) (active : J → Prop) [DecidablePred active]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] {v : PowerSeries K}
    (d : SigmaFormalChart W v) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)
    (T : A →+ W.Point) (l : L →+ W.Point) (hi : Function.Injective T)
    (tors : ∀ a, ∃ n : ℕ, 0 < n ∧ n • a = (0 : A))
    (hl : ∀ z (n : ℕ), 0 < n → n • l z = 0 → l z = 0)
    (hx : ∀ a z, C₀.x a z = affineCoords W (T a + l z) false)
    (hy : ∀ a z, C₀.y a z = 2*affineCoords W (T a + l z) true)
    (hm : ∀ a b z w, C₀.m a b z w = curveBoxSlope W (T a + l z) (T b + l w))
    (t : J → K) (j : J) (q : L) (hq : l q = d.germPoint (t j))
    (hu : D.B*‖t j‖ < 1) (hu₀ : t j ≠ 0) (hQ : d.germPoint (t j) ≠ 0)
    (hqx : affineCoords W (d.germPoint (t j)) false = hValue d.t (t j) / hValue d.w (t j))
    (hqy : affineCoords W (d.germPoint (t j)) true = -1 / hValue d.w (t j))
    (a b : A) (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b) (op : a ≠ -b)
    (z w : L) (c : W.Point → K)
    (frame : active j → CurveBoxRegularFrame (T b + l w) (d.germPoint (t j))
      (hValue d.t (t j)) d.germPoint c) :
    (if active j then c (T a + l z) else 1) * C₀.factor active t a b z w j = 1 := by
  by_cases h : active j
  · have sep := curveBoxShiftSeparation W T l hi tors hl ha hb ne op z w q (hq.trans_ne hQ)
    dsimp only at sep
    rw [hq] at sep
    obtain ⟨hp,hn,_,pu,pq,uq,se,sum⟩ := sep
    have add : T (a+b) + l (z+w) = (T a+l z)+(T b+l w) := by
      rw [map_add,map_add,add_add_add_comm]
    obtain ⟨x,y,_⟩ := C₀.bound (a+b) (fun e => op (eq_neg_of_add_eq_zero_left e)) (z+w)
    rw [hx,add] at x
    rw [hy,add] at y
    simp only [factor,if_pos h,hx,hy,hm,add]
    exact D.shiftMultiplier p d h₁ h₂ h₃ ht hX hY hu hu₀ hQ hqx hqy
      _ _ hp hn pu pq uq se sum ⟨x,y⟩ c (frame h)
  · simp [factor,h]

end Q484.JointCrystal.CurveBoxShiftData

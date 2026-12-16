import Q484.JointCrystal.CurveBoxVectorBound
import Q484.JointCrystal.CurveBoxVectorAux
import Q484.Crystal.TraceSlopeBallPoint

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height
set_option maxHeartbeats 2400000

theorem curveBoxVectorPrimeBound {K G : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [DecidableEq K] [AddCommGroup G]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1)
    (basis : ∀ N : ℕ, 0 < N → N.Coprime p → killedBy N W.Point ≃+ ZMod N × ZMod N)
    (π : G →+ W.Point) (T : curveBoxPrimeUnion p W.Point →+ G)
    (lift : π.comp T = (curveBoxPrimeUnion p W.Point).subtype)
    (b : G → K) (add : ∀ P Q : G, π P ≠ 0 → π Q ≠ 0 →
      affineCoords W (π P) false ≠ affineCoords W (π Q) false →
      b (P+Q) = b P + b Q - curveBoxSlope W (π P) (π Q))
    (a : curveBoxPrimeUnion p W.Point) (ne : a ≠ 0) :
    ‖affineCoords W a.val false‖ ≤ 1 ∧ ‖b (T a)‖ ≤ 1 := by
  have hx (t : curveBoxPrimeUnion p W.Point) (ht : t ≠ 0) :
      ‖affineCoords W t.val false‖ ≤ 1 := by
    obtain ⟨m,hm,hp,eq⟩ := t.property
    have unit : ‖(m : K)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr hp.symm
    have h := trace_slope_ball_point W h₁ h₂ h₃ ha hb t.val
      (fun e => ht (Subtype.ext e)) m eq (Nat.cast_ne_zero.mpr hm.ne') unit.le
    simpa only [unit,one_pow,div_one] using h
  obtain ⟨n,_,hp,hn⟩ := a.property
  obtain ⟨a',avoid⟩ := curveBoxPrimeAux p basis a ne
  have inj : Function.Injective (π.comp T) := by
    rw [lift]
    exact fun _ _ e => Subtype.ext e
  have eq (t : curveBoxPrimeUnion p W.Point) : π (T t) = t.val := DFunLike.congr_fun lift t
  refine ⟨hx a ne,curveBoxVectorBound p W h₁ h₂ h₃ π T inj b add ?_ a ne n ?_
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hp.symm) a' (fun i _ => avoid i)⟩
  · intro t ht
    rw [eq]
    exact hx t ht
  · exact Subtype.ext hn

end Q484.JointCrystal

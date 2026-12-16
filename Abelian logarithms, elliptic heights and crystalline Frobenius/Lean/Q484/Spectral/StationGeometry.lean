import Q484.Spectral.StationAbscissa

namespace Q484.Spectral

theorem stationGeometry {s : ℕ} {U : ℝ}
    (hs : 0 < s) (hu : 8 ≤ U) (hsize : (s : ℝ) ≤ U)
    (Δ : Set (ℝ × ℝ) → ℝ)
    (lower : ∀ p q r v, cartesianLength q r ≤ Δ {p,q,r,v})
    (tree : ∀ p q r v, Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (i : Fin s) :
    let x := stationAbscissa s U
    let η := (U^20)⁻¹
    let a := Δ {(x i.val,0), stationPoint η (x i.val),
      stationPoint η (x (i.val+1)), (x (i.val+1),0)}
    let u := stationProjection x s i.val
    let ℓ := stationLength x η s i.val
    (U^4)⁻¹ ≤ ℓ ∧ u ≤ ℓ ∧ ℓ - u ≤ 2 * η ∧ 0 < a ∧ a ≤ 2 * ℓ := by
  intro x η a u ℓ
  obtain ⟨h0, _, hx, hstep, hm⟩ := stationAbscissa_bounds hs hu hsize
  have hp : 0 < U := by linarith
  have hn (k : ℕ) (hk : k < s) : 0 ≤ x k := by
    cases k with
    | zero => exact h0.ge
    | succ k => exact (hx k (by omega)).1
  have h1 : x (i.val+1) ≤ 1/2 := (hx i.val i.isLt).2.2
  have hi := hn i.val i.isLt
  have h := stationLengthBounds (x := x) i.isLt (hm i.val i.isLt)
    (by linarith only [hi, h1]) (by unfold η; positivity : 0 ≤ η)
  refine ⟨le_trans ?_ h.1, h.1, h.2, stationScale Δ lower tree hu i.isLt hi h1
    (hstep i.val i.isLt)⟩
  simpa only [stationProjection, ite_eq_right i.isLt.ne] using hstep i.val i.isLt

end Q484.Spectral

import Q484.Height.BernardiPoleNear

namespace Q484.Height
open Filter Topology

theorem bernardi_pole_projective (p : ℕ) [Fact p.Prime] {G : Type*} [Zero G]
    (l : Filter G) (W : WeierstrassCurve.Affine ℚ) (x y : G → ℚ) (r s : G → ℚ_[p])
    (hr : Tendsto r l (𝓝 0)) (hs : Tendsto s l (𝓝 0))
    (hy : ∀ᶠ A in l, A ≠ 0 → y A ≠ 0)
    (eqn : ∀ᶠ A in l, A ≠ 0 → W.Equation (x A) (y A))
    (er : ∀ᶠ A in l, A ≠ 0 → r A = (x A : ℚ_[p]) / (y A : ℚ_[p]))
    (es : ∀ᶠ A in l, A ≠ 0 → s A = (y A : ℚ_[p])⁻¹) :
    ∀ᶠ A in l, A ≠ 0 → bernardiVal p (x A) < 0 := by
  let D : G → ℚ_[p] := fun A =>
    1 + W.a₁*r A + W.a₃*s A - W.a₂*r A^2 - W.a₄*r A*s A - W.a₆*s A^2
  have hd : Tendsto D l (𝓝 1) := by
    have c (a : ℚ_[p]) : Tendsto (fun _ : G => a) l (𝓝 a) := tendsto_const_nhds
    simpa [D] using (((((c 1).add ((c W.a₁).mul hr)).add ((c W.a₃).mul hs)).sub
      ((c W.a₂).mul (hr.pow 2))).sub (((c W.a₄).mul hr).mul hs)).sub
      ((c W.a₆).mul (hs.pow 2))
  have hu : Tendsto (fun A => r A^2 / D A) l (𝓝 0) := by
    have ht := (hr.pow 2).div hd one_ne_zero
    rw [zero_pow (by decide : 2 ≠ 0), zero_div] at ht
    exact ht
  have dne : ∀ᶠ A in l, D A ≠ 0 :=
    hd.eventually (continuousAt_id.eventually_ne (show id (1 : ℚ_[p]) ≠ 0 from one_ne_zero))
  filter_upwards [hy, eqn, er, es, dne,
    hu.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℚ_[p])‖ < 1))]
    with A ya qa ra sa da small ha
  have ny : (y A : ℚ_[p]) ≠ 0 := by exact_mod_cast ya ha
  have q := (W.equation_iff _ _).mp (qa ha)
  have q' := congrArg (fun t : ℚ => (t : ℚ_[p])) q
  push_cast at q'
  have e : D A = (x A : ℚ_[p]) * r A^2 := by
    unfold D
    rw [ra ha, sa ha]
    field_simp
    linear_combination q'
  have nd : D A ≠ 0 := da
  have nx : (x A : ℚ_[p]) ≠ 0 := by
    intro h
    exact nd (by rw [e, h, zero_mul])
  have inv : (x A : ℚ_[p])⁻¹ = r A^2 / D A := by
    apply (eq_div_iff nd).mpr
    rw [e, inv_mul_cancel_left₀ nx]
  apply bernardi_pole_norm p (show x A ≠ 0 by exact_mod_cast nx)
  rw [inv]
  exact small

end Q484.Height

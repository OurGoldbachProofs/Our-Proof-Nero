import Mathlib

namespace Q484.Local
open Filter Topology MvPolynomial

variable {F : Type} [NontriviallyNormedField F] [CompleteSpace F] {l : ℕ} {r : ℝ}

private theorem discGroup {I J : Type} {a : I × J → F} {y : F} (ha : HasSum a y) :
    HasSum (fun i => ∑' j, a (i,j)) y := by
  exact (ha.summable.prod.hasSum_iff).mpr (ha.summable.tsum_prod.symm.trans ha.tsum_eq)

private theorem discCancel {I : Type} {a : I → F} {z : F} (hz : z ≠ 0)
    (h : Summable (fun i => a i * z)) : Summable a := by
  simpa only [mul_inv_cancel_right₀ hz] using h.mul_right z⁻¹

private theorem discScalarZero (a : ℕ → F) (hr : 0 < r)
    (ha : ∀ x : F, ‖x‖ ≤ r → HasSum (fun i => a i * x ^ i) 0) (i : ℕ) :
    a i = 0 := by
  have step (b : ℕ → F) (h : ∀ x : F, ‖x‖ ≤ r → HasSum (fun n => b n * x ^ n) 0) :
      HasFPowerSeriesAt (fun _ : F => (0 : F)) (FormalMultilinearSeries.ofScalars F b) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [Metric.ball_mem_nhds (0 : F) hr] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    exact (h x hx.le).congr_fun fun n => mul_comm _ _
  have he := (step a ha).eq_formalMultilinearSeries
    (step (fun _ => 0) (by intros; simp))
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun s : FormalMultilinearSeries F F F => s.coeff i) he

set_option maxHeartbeats 1400000 in
theorem discSeriesZero (a : (Fin l → ℕ) → F) (hr : 0 < r)
    (ha : ∀ x : Fin l → F, ‖x‖ ≤ r → HasSum (fun j => a j * ∏ i, x i ^ j i) 0)
    (j : Fin l → ℕ) : a j = 0 := by
  induction l with
  | zero =>
    have he := (ha 0 (by rw [norm_zero]; exact hr.le)).tsum_eq
    rw [tsum_eq_single j (fun k hk => (hk (Subsingleton.elim _ _)).elim)] at he
    simpa using he
  | succ l ih =>
    let e := Fin.consEquiv (fun _ : Fin (l+1) => ℕ)
    obtain ⟨⟨m,t⟩,rfl⟩ := e.surjective j
    refine ih (fun s => a (e (m,s))) ?_ t
    intro y hy
    let A := fun (p : ℕ × (Fin l → ℕ)) => a (e p) * ∏ i, y i ^ p.2 i
    have hs (x : F) (hx : ‖x‖ ≤ r) : HasSum (fun p => A p * x ^ p.1) 0 := by
      let z : Fin (l+1) → F := Fin.cons x y
      have hz : ‖z‖ ≤ r := by
        apply (pi_norm_le_iff_of_nonneg hr.le).mpr
        intro i
        cases i using Fin.cases with
        | zero => simpa [z] using hx
        | succ i => simpa [z] using (norm_le_pi_norm y i).trans hy
      refine (e.hasSum_iff.mpr (ha z hz)).congr_fun ?_
      intro p
      simp only [Function.comp_apply, Fin.prod_univ_succ]
      simp [A, z, e, Fin.consEquiv, mul_assoc, mul_comm, mul_left_comm]
    have he := discScalarZero (fun b => ∑' s, A (b,s)) hr (by
      intro x hx
      simpa only [tsum_mul_right] using discGroup (hs x hx)) m
    obtain ⟨x,hx,hxr⟩ := NormedField.exists_norm_lt F hr
    have hsm : Summable (fun s => A (m,s)) :=
      discCancel (pow_ne_zero m (norm_pos_iff.mp hx)) ((hs x hxr.le).summable.prod_factor m)
    exact hsm.hasSum_iff.mpr he

theorem discSeriesUnique (a b : (Fin l → ℕ) → F) (f : (Fin l → F) → F) (hr : 0 < r)
    (ha : ∀ x, ‖x‖ ≤ r → HasSum (fun j => a j * ∏ i, x i ^ j i) (f x))
    (hb : ∀ x, ‖x‖ ≤ r → HasSum (fun j => b j * ∏ i, x i ^ j i) (f x))
    (j : Fin l → ℕ) : a j = b j := by
  apply sub_eq_zero.mp
  refine discSeriesZero (fun t => a t - b t) hr ?_ j
  intro x hx
  simpa only [sub_mul, sub_self] using (ha x hx).sub (hb x hx)

theorem discUnique (b c : (Fin l → ℕ) → F) (w : Fin l → F) (f : (Fin l → F) → F)
    (hr : 0 < r)
    (hc : ∀ ξ, ‖ξ‖ ≤ r → HasSum (fun j => c j * ∏ i, ξ i ^ j i) (f ξ))
    (hb : ∀ ξ, ‖ξ‖ ≤ r → HasSum (fun p : (Fin l → ℕ) × (Fin l → ℕ) =>
      b p.1 * (∏ i, (X i + C (w i)) ^ p.1 i).coeff (Finsupp.equivFunOnFinite.symm p.2) *
        ∏ i, ξ i ^ p.2 i) (f ξ)) (j : Fin l → ℕ) :
    HasSum (fun k => b k * (∏ i, (X i + C (w i)) ^ k i).coeff
      (Finsupp.equivFunOnFinite.symm j)) (c j) := by
  let a := fun (t k : Fin l → ℕ) => b k * (∏ i, (X i + C (w i)) ^ k i).coeff
      (Finsupp.equivFunOnFinite.symm t)
  have hs (ξ : Fin l → F) (hx : ‖ξ‖ ≤ r) :
      HasSum (fun p : (Fin l → ℕ) × (Fin l → ℕ) => a p.1 p.2 * ∏ i, ξ i ^ p.1 i) (f ξ) :=
    (Equiv.prodComm _ _).hasSum_iff.mpr (hb ξ hx)
  obtain ⟨x,hx,hxr⟩ := NormedField.exists_norm_lt F hr
  have hsm : Summable (a j) := discCancel
    (z := ∏ i, x ^ j i) (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (norm_pos_iff.mp hx))
    ((hs (fun _ => x) ((pi_norm_le_iff_of_nonneg hr.le).mpr fun _ => hxr.le)).summable.prod_factor j)
  apply hsm.hasSum_iff.mpr
  refine discSeriesUnique (fun t => ∑' k, a t k) c f hr ?_ hc j
  intro ξ hx
  simpa only [tsum_mul_right] using discGroup (hs ξ hx)

end Q484.Local

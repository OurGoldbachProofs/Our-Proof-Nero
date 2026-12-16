import Q484.Local.RegisterJet
import Q484.Tensor.Joint

namespace Q484.Criterion
open NumberField MvPolynomial Q484.Local Q484.Tensor Q484.Smooth
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem envelopeEmbeddingBound {family : F → Prop} {H : ℝ}
    (h : jointEnvelope family H) (τ : F →ₐ[ℚ] ℂ) {x : F} (hx : family x) :
    ‖τ x‖ ≤ Real.exp (H * Module.finrank ℚ F) := by
  obtain ⟨f,a,_,ha,_,ca,cost⟩ := h
  have hs := cost ∅
  simp only [coefficientCost, Finset.sum_empty, zero_add] at hs
  have hsingle (v : InfinitePlace F) : a v ≤ H * Module.finrank ℚ F := by
    have hd : 0 < (Module.finrank ℚ F : ℝ) := by
      exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F)
    have hm : 1 ≤ (v.mult : ℝ) := by
      rw [InfinitePlace.mult]
      split <;> norm_num
    have hb : (v.mult : ℝ) / Module.finrank ℚ F * a v ≤ H :=
      (Finset.single_le_sum (f := fun w : InfinitePlace F =>
        (w.mult : ℝ) / Module.finrank ℚ F * a w)
        (fun w _ => mul_nonneg (by positivity) (ha w)) (Finset.mem_univ v)).trans hs
    rw [div_mul_eq_mul_div] at hb
    exact (le_mul_of_one_le_left (ha v) hm).trans ((div_le_iff₀ hd).mp hb)
  have he := (ca (InfinitePlace.mk τ.toRingHom) x hx).trans
    (Real.exp_le_exp.mpr (hsingle _))
  rw [InfinitePlace.norm_embedding_eq] at he
  exact he

theorem registerMass {P I V Drow : Type} [AddCommGroup I] [Fintype V]
    {m₀ s₀ rows degree : ℕ} {y Hrow prec m : ℝ}
    {K : P → Type} [∀ v, NormedField (K v)] [∀ v, Algebra F (K v)]
    {π : P → Equiv.Perm (I × Drow)}
    {raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × Drow) (I × Drow) (MvPolynomial V F)}
    {selected : Finset I} {finBound : FinitePlace F → ℝ} {aa : InfinitePlace F → ℝ}
    {good : FinitePlace F → I → Prop} {good' : InfinitePlace F → I → Prop}
    {original : ∀ v, waveDomain m₀ s₀ y → Matrix (I × Drow) (I × Drow) (K v)}
    {x : ∀ v, V → K v}
    (h : RegisterJetInputs m₀ s₀ y K π raw selected rows Hrow finBound aa good good'
      degree original x prec m)
    (v : P) (t : Fin (m₀*s₀) × Bool) (z : ℤ)
    (hz : |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊) (i j : I × Drow) :
    let p := waveShear (π v) (raw t z) i j
    p.totalDegree ≤ degree ∧ ∀ τ : F →ₐ[ℚ] ℂ,
      ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤
        ((degree : ℝ) + 1)^Fintype.card V * Real.exp (Hrow * Module.finrank ℚ F) := by
  intro p
  let u : waveDomain m₀ s₀ y := ⟨(t,z),hz⟩
  have hd : p.totalDegree ≤ degree := h.hdeg u (π v i) (π v j)
  refine ⟨hd, fun τ => ?_⟩
  have hc : (p.support.card : ℝ) ≤ ((degree : ℝ) + 1)^Fintype.card V := by
    exact_mod_cast joint_support_card p hd
  have he (e : V →₀ ℕ) : ‖τ (p.coeff e)‖ ≤ Real.exp (Hrow * Module.finrank ℚ F) := by
    change ‖τ ((raw t z (π v i) (π v j)).coeff e)‖ ≤ _
    by_cases hb : (π v i).1 = (π v j).1
    · apply envelopeEmbeddingBound (h.hrow (π v i).1) τ
      refine ⟨u, (π v i).2, (π v j).2, e, ?_⟩
      change (raw t z (π v i) ((π v i).1, (π v j).2)).coeff e = _
      rw [hb, Prod.mk.eta]
    · rw [h.block t z _ _ hb]
      simpa using (Real.exp_pos (Hrow * Module.finrank ℚ F)).le
  refine (Finset.sum_le_sum (s := p.support) (fun e _ => he e)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

end Q484.Criterion

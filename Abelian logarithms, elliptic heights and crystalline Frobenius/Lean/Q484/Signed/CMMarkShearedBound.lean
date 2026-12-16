import Q484.Signed.CMMarkShearedSymbol

namespace Q484.Signed
open Q484.HeightGrid
variable {K F I T Z : Type} [NormedField K] [IsUltrametricDist K]
    [Field F] {m : ℕ}

theorem cm_sheared_symbol_bound
    (P : Fin m → Polynomial (MvPolynomial (Fin m) (MvPolynomial (MarkParam I T) F)))
    (hd : ∀ i, (P i).natDegree ≤ 2) (hx : ∀ i, (P i).eval 1 = MvPolynomial.X i)
    (φ : MvPolynomial (MarkParam I T) F →+* K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (S : Finset (Fin m → ℕ)) (W : ↥S → MarkSeries I T F Z)
      (c : I → F) (J cut : ℕ) (A r : ℝ) (a : (Fin m → ℕ) → K),
      0 ≤ A → 0 ≤ r → r ≤ 1 →
      (∀ t ∈ S, ∑ k, t k ≤ J) →
      (∀ t ∈ S, ∀ u, u ≤ t → u ∈ S) →
      (∀ t h, ‖φ ((W t).layer c h)‖ ≤ A * r^h) →
      (∀ t, HasSum (fun h => φ ((W t).layer c h)) (a t.val)) →
      ∀ u v, ‖cmJetMatrix S a u v -
        cmJetMatrix S (φ ∘ cmShearedSymbol S P W c J cut) u v‖ ≤
        A * B^J * r^(cut+1-2*J) := by
  classical
  let P' := fun i => (P i).map (MvPolynomial.map φ)
  have hd' : ∀ i, (P' i).natDegree ≤ 2 :=
    fun i => Polynomial.natDegree_map_le.trans (hd i)
  have hx' : ∀ i, (P' i).eval 1 = MvPolynomial.X i := by
    intro i
    have h := Polynomial.eval_map_apply (p := P i) (MvPolynomial.map φ) 1
    rw [map_one, hx, MvPolynomial.map_X] at h
    exact h
  obtain ⟨B,hB,hn⟩ := cm_shear_fixed_bound P'
  refine ⟨B,hB,?_⟩
  intro S W c J cut A r a hA hr hr' hJ hS hb hs u v
  have hB₀ := zero_le_one.trans hB
  by_cases hv : v.val ≤ u.val
  · simp only [cmJetMatrix,Matrix.of_apply,ite_eq_left hv,Function.comp_apply,
      cm_sheared_symbol_eval]
    let w : ↥S := ⟨u.val-v.val,hS _ u.property _ tsub_le_self⟩
    let f := fun h (t : Fin m → ℕ) => if ht : t ∈ S then φ ((W ⟨t,ht⟩).layer c h) else 0
    exact cm_sheared_mv_cut P' S f J cut hA hB hr hr' hJ hd' hx' hn
      (fun h t ht => by simpa only [f,dite_eq_left ht] using hb ⟨t,ht⟩ h)
      w.val w.property (a w.val) (by simpa only [f,dite_eq_left w.property] using hs w)
  · simp only [cmJetMatrix,Matrix.of_apply,ite_eq_right hv,sub_self,norm_zero]
    positivity

end Q484.Signed

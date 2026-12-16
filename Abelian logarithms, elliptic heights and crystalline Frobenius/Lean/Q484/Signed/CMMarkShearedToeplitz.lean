import Q484.Signed.CMMarkShearedMVCut
import Q484.Signed.CMMarkShearFixedBound
import Q484.Signed.CMMarkWeightedFull
import Q484.Signed.CMMarkJetError

namespace Q484.Signed
open Q484.HeightGrid
variable {K F I T : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Field F] [NumberField F] {c : I → F} {φ : MvPolynomial (MarkParam I T) F →+* K}
    {R : MarkParam I T → ℝ} {base N factor cut d j m : ℕ}

noncomputable def cmShearedCoefficient {Z : Type} (S : Finset (Fin m → ℕ))
    (P : Fin m → Polynomial (MvPolynomial (Fin m) K))
    (W : ↥S → MarkSeries I T F Z) (c : I → F) (φ : MvPolynomial (MarkParam I T) F →+* K)
    (J cut : ℕ) (u : Fin m → ℕ) : K :=
  cmShearedCut (fun h k => ∑ t ∈ S, (if ht : t ∈ S then φ ((W ⟨t,ht⟩).layer c h) else 0) *
    cmShearEntry P t u k) J cut

theorem cm_mark_sheared_toeplitz (P : Fin m → Polynomial (MvPolynomial (Fin m) K))
    (hd : ∀ i, (P i).natDegree ≤ 2) (hx : ∀ i, (P i).eval 1 = MvPolynomial.X i)
    (S : Finset (Fin m → ℕ)) (h0 : 0 ∈ S)
    (hS : ∀ t ∈ S, ∀ u, u ≤ t → u ∈ S) (J α β : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (A D : ℝ) (a : (Fin m → ℕ) → K) (M : Matrix ↥S ↥S K),
      0 ≤ A → 1 ≤ D → (∀ t ∈ S, ∑ k, t k ≤ J) →
      CMMarkWeighted c φ R base N factor cut (fun t : ↥S => ∑ k, t.val k) d j A α β D M →
      CMJetError (fun t : ↥S => ∑ k, t.val k) A D ((1/2 : ℝ)^(cut+1)) (cmJetMatrix S a) M →
      ∃ Z : Type, ∃ W : ↥S → MarkSeries I T F Z,
        (∀ t, (W t).layerIntegral c base N factor cut (d+α*J) (j+β*J)) ∧
        (∀ t h, h ≤ cut → ∀ b ∈ (W t).terms h, ((W t).jet h b).totalDegree ≤ d+α*J) ∧
        ∀ u v, ‖cmJetMatrix S a u v -
          cmJetMatrix S (cmShearedCoefficient S P W c φ J cut) u v‖ ≤
          A * D^J * B^J * (1/2 : ℝ)^(cut+1-2*J) := by
  classical
  obtain ⟨B,hB,hn⟩ := cm_shear_fixed_bound P
  refine ⟨B,hB,?_⟩
  intro A D a M hA hD hr hM hU
  have hD₀ := zero_le_one.trans hD
  have hB₀ := zero_le_one.trans hB
  have hr' : ∀ t : ↥S, ∑ k, t.val k ≤ J := fun t => hr t.val t.property
  let o : ↥S := ⟨0,h0⟩
  obtain ⟨Z,Q,hp,hb,_,hg,hi⟩ := hM.full hD hr'
  let W := fun t => Q t o
  refine ⟨Z,W,fun t => hi t o,fun t => hg t o,?_⟩
  intro u v
  by_cases hv : v.val ≤ u.val
  · simp only [cmJetMatrix,Matrix.of_apply,ite_eq_left hv]
    let w : ↥S := ⟨u.val-v.val,hS _ u.property _ tsub_le_self⟩
    let f := fun h (t : Fin m → ℕ) => if ht : t ∈ S then φ ((W ⟨t,ht⟩).layer c h) else 0
    have herr := cm_sheared_mv_cut P S f J cut (mul_nonneg hA (pow_nonneg hD₀ J)) hB
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hr hd hx hn
      (fun h t ht => by simpa only [f,dif_pos ht,W] using hb ⟨t,ht⟩ o h)
      w.val w.property (M w o) (by simpa only [f,dif_pos w.property,W] using hp w o)
    rw [← sub_add_sub_cancel (a (u.val-v.val)) (M w o)]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ herr)
    have h := hU.error w o
    rw [show cmJetMatrix S a w o = a (u.val-v.val) by simp [cmJetMatrix,w,o]] at h
    refine h.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD
        ((Nat.sub_le _ _).trans (hr' w))) hA).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB))
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le _ _)
  · simp only [cmJetMatrix,Matrix.of_apply,ite_eq_right hv,sub_self,norm_zero]
    positivity

end Q484.Signed

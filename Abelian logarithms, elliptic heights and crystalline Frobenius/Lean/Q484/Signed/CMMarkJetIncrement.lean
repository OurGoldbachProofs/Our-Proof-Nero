import Q484.Signed.CMMarkJetLinear
import Q484.Signed.CMMarkWeightedJet
import Q484.Signed.CMMarkJetError

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField
open scoped Classical

variable {F I J K : Type} [Field F] [NumberField F] [NormedField K]
    {base N factor cut d : ℕ} {A B δ : ℝ}

noncomputable def cmMarkJetIncrement (axis : Fin d) (z : K) (t : Fin d → ℕ) : K :=
  if t = 0 then z else if t = Pi.single axis 1 then 1 else 0

private theorem cm_increment_one (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (ξ : MarkIndex I J) :
    MatrixExpansion c φ R base N factor cut 1 0 1 (Matrix.of fun _ _ : Unit => (1 : K)) := by
  have h := cm_mark_jet_term (base := base) (N := N) (factor := factor) (cut := cut)
    (u := 0) (v := 0) (d := 1) (A := 1) c φ R ξ 1
    (by simp) (by decide) (by decide) ⟨1,by simp⟩ (by simp)
  simpa only [map_one] using h

theorem cm_mark_jet_increment [CompleteSpace K] [IsUltrametricDist K] (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (ξ : MarkIndex I J) (w : F) (axis : Fin d)
    (S : Finset (Fin d → ℕ)) (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (hd : ∃ z : 𝓞 F, (N : F)*w = algebraMap (𝓞 F) F z)
    (hz : ‖σ w * x (.inl ξ)‖ ≤ A) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    CMMarkWeighted c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      (fun r : ↥S => ∑ i, r.val i) 1 0 A 0 1 B
      (cmJetMatrix S (cmMarkJetIncrement axis (σ w * x (.inl ξ)))) := by
  apply cm_mark_weighted_jet S hS _ (zero_le_one.trans hA) (zero_le_one.trans hB)
  intro t _
  have hab : A ≤ A * B^(∑ i, t i) :=
    le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ hB)
  simp only [cmMarkJetIncrement,zero_mul,add_zero]
  by_cases ht : t = 0
  · simp only [ite_eq_left ht]
    have h := cm_mark_jet_linear_mul (base := base) (N := N) (factor := factor) (cut := cut)
      (u := 0) (v := 1) c σ x R ξ w (le_refl _) (le_refl _) (by simpa using hd)
      (by decide) (by decide)
    exact h.mono le_rfl (Nat.zero_le _) (by rw [← norm_mul]; exact hz.trans hab)
  rw [ite_eq_right ht]
  by_cases e : t = Pi.single axis 1
  · rw [ite_eq_left e]
    exact (cm_increment_one c _ R ξ).mono le_rfl (Nat.zero_le _) (hA.trans hab)
  rw [ite_eq_right e]
  exact cm_mark_zero_entry (zero_le_one.trans (hA.trans hab))

private theorem cm_increment_bound (axis : Fin d) (z : K) (hz : ‖z‖ ≤ A)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (t : Fin d → ℕ) :
    ‖cmMarkJetIncrement axis z t‖ ≤ A * B^(∑ i, t i) := by
  apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ hB))
  unfold cmMarkJetIncrement
  split
  · exact hz
  split
  · rwa [norm_one]
  · rw [norm_zero]
    exact zero_le_one.trans hA

theorem cm_mark_jet_increment_error (axis : Fin d) (S : Finset (Fin d → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S) (z z' : K)
    (hz : ‖z‖ ≤ A) (hz' : ‖z'‖ ≤ A) (he : ‖z-z'‖ ≤ A*δ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hδ : 0 ≤ δ) :
    CMJetError (fun r : ↥S => ∑ i, r.val i) A B δ
      (cmJetMatrix S (cmMarkJetIncrement axis z)) (cmJetMatrix S (cmMarkJetIncrement axis z')) := by
  refine cm_mark_jet_error S hS _ _ (zero_le_one.trans hA) (zero_le_one.trans hB) hδ
    (fun t _ => cm_increment_bound axis z hz hA hB t)
    (fun t _ => cm_increment_bound axis z' hz' hA hB t) ?_
  intro t _
  by_cases ht : t = 0
  · subst t
    simpa [cmMarkJetIncrement] using he
  simp only [cmMarkJetIncrement,ite_eq_right ht,sub_self,norm_zero]
  exact mul_nonneg (mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans hB) _)) hδ

theorem CMJetError.add_increment [IsUltrametricDist K] {S : Finset (Fin d → ℕ)}
    {M D : Matrix ↥S ↥S K} (h : CMJetError (fun r : ↥S => ∑ i, r.val i) A B δ M D)
    (axis : Fin d) (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (z : K) (hz : ‖z‖ ≤ A) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    CMJetError (fun r : ↥S => ∑ i, r.val i) A B δ
      (M + cmJetMatrix S (cmMarkJetIncrement axis z))
      (D + cmJetMatrix S (cmMarkJetIncrement axis z)) := by
  have b := cm_mark_jet_bound S hS (cmMarkJetIncrement axis z)
    (zero_le_one.trans hA) (zero_le_one.trans hB) (fun t _ => cm_increment_bound axis z hz hA hB t)
  refine ⟨h.left.add b,h.right.add b,?_⟩
  rw [add_sub_add_right_eq_sub]
  exact h.diff

end Q484.Signed

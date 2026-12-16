import Q484.Signed.CMMarkJetIncrement
import Q484.Signed.CMMarkUnitJet
import Q484.Signed.CMMarkTaylorCoefficients
import Q484.HeightGrid.StationPolynomialInverse

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField
open scoped Classical

variable {F I J K : Type} [Field F] [NumberField F] [NormedField K]
    {base N factor cut k d : ℕ} {A B : ℝ}

private noncomputable def cmChiTerm (ξ : MarkIndex I J) (q : MvPolynomial (MarkParam I J) F) :
    MarkSeries I J F Unit where
  terms h := if h = 0 then {()} else ∅
  jet _ _ := q
  index _ _ _ := .inl ξ

private theorem cm_chi_term (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (ξ : MarkIndex I J) (q : MvPolynomial (MarkParam I J) F)
    (hq : q.totalDegree ≤ d) 
    (hd : clearsGrid k.factorial q) (ha : ‖φ q‖ ≤ A) :
    MatrixExpansion c φ R base N factor cut d k A (Matrix.of fun _ _ : Unit => φ q) := by
  have layer (h : ℕ) : (cmChiTerm ξ q).layer c h = if h = 0 then q else 0 := by
    by_cases e : h = 0
    · subst h
      simp [MarkSeries.layer,markedLayer,cmChiTerm]
    · simp [MarkSeries.layer,markedLayer,cmChiTerm,e]
  have zero (h : ℕ) (b : Unit) (hb : b ∈ (cmChiTerm ξ q).terms h) : h = 0 := by
    by_contra e
    simp [cmChiTerm,e] at hb
  refine ⟨Unit,fun _ _ => cmChiTerm ξ q,?_,?_,?_,?_,?_⟩
  · intro i j
    refine (hasSum_ite_eq (0 : ℕ) (φ q)).congr_fun ?_
    intro h
    by_cases e : h = 0 <;> simp [layer,e]
  · intro i j h
    rw [layer]
    by_cases e : h = 0
    · simpa [e] using ha
    · rw [if_neg e,map_zero,norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans ha) (by positivity)
  · intro i j h b hb
    have e := zero h b hb
    subst h
    simpa [cmChiTerm] using ha
  · exact fun _ _ _ _ _ _ => hq
  · intro i j h _ b hb
    have e := zero h b hb
    subst h
    refine ⟨[],k,0,0,by simp,by simp,le_rfl,by simp,by simp,?_⟩
    simpa [MarkSeries.term,cmChiTerm] using hd


noncomputable def cmMarkChiAxis (axis : Fin d) (z : K) (t : Fin d → ℕ) : K :=
  if t = Pi.single axis (t axis) then z^(t axis) / ((t axis).factorial : K) else 0

theorem cm_chi_sum (axis : Fin d) (t : Fin d → ℕ)
    (ht : t = Pi.single axis (t axis)) : ∑ i, t i = t axis := by
  refine Finset.sum_eq_single_of_mem axis (Finset.mem_univ _) ?_
  intro i _ hi
  exact (congrFun ht i).trans (Pi.single_eq_of_ne hi _)

private theorem cm_chi_neg_clear {V : Type} (i : V) :
    clearsGrid 1 (-X i : MvPolynomial V F) := by
  refine ⟨-X i,?_⟩
  rw [Nat.cast_one,map_one,one_mul,map_neg,map_X]

private theorem cm_chi_polynomial (σ : F →+* K) (x : MarkParam I J → K)
    (ξ : MarkIndex I J) (z : K) (hsign : z = x (.inl ξ) ∨ z = -x (.inl ξ)) :
    ∃ q : MvPolynomial (MarkParam I J) F, q.totalDegree ≤ 1 ∧ clearsGrid 1 q ∧
      ((eval x).comp (MvPolynomial.map σ)) q = z := by
  have h : clearsGrid 1 (X (.inl ξ) : MvPolynomial (MarkParam I J) F) :=
    ⟨X (.inl ξ),by simp⟩
  have hd : (X (.inl ξ) : MvPolynomial (MarkParam I J) F).totalDegree ≤ 1 :=
    (totalDegree_X _).le
  have he : ((eval x).comp (MvPolynomial.map σ)) (X (.inl ξ)) = x (.inl ξ) := by
    rw [RingHom.comp_apply,map_X,eval_X]
  rcases hsign with e|e
  · exact ⟨X (.inl ξ),hd,h,he.trans e.symm⟩
  · refine ⟨(-X (.inl ξ) : MvPolynomial (MarkParam I J) F),?_,cm_chi_neg_clear _,?_⟩
    · rw [totalDegree_neg]
      exact hd
    · rw [map_neg,he,e]

theorem cm_chi_power (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (ξ : MarkIndex I J) (q : MvPolynomial (MarkParam I J) F)
    (hq : q.totalDegree ≤ 1) (hi : clearsGrid 1 q) (k : ℕ)
    (ha : ‖φ q ^ k / (k.factorial : K)‖ ≤ A) :
    MatrixExpansion c φ R base N factor cut k k A
      (Matrix.of fun _ _ : Unit => φ q ^ k / (k.factorial : K)) := by
  have hc : clearsGrid k.factorial
      (C ((k.factorial : F)⁻¹) : MvPolynomial (MarkParam I J) F) := by
    refine ⟨1,?_⟩
    rw [← map_mul,mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k),map_one,map_one]
  have he : φ (C ((k.factorial : F)⁻¹)) = (k.factorial : K)⁻¹ := by
    change (φ.comp C) ((k.factorial : F)⁻¹) = _
    rw [map_inv₀,map_natCast]
  have eq : φ (q^k * C ((k.factorial : F)⁻¹)) = φ q ^ k / (k.factorial : K) := by
    rw [map_mul,map_pow,he,div_eq_mul_inv]
  simp only [← eq] at ha ⊢
  refine cm_chi_term c φ R ξ _ ?_ ?_ ha
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,add_zero]
    apply (totalDegree_pow _ _).trans
    simpa using Nat.mul_le_mul_left k hq
  · simpa using (hi.pow k).mul hc

variable (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K]

theorem cm_chi_norm (z : K) (hz : ‖z‖ ≤ B) (k : ℕ) :
    ‖z^k / (k.factorial : K)‖ ≤ (B * (p : ℝ))^k := by
  have h : ‖(k.factorial : K)⁻¹‖ ≤ (p : ℝ)^k := by
    simpa [cmMarkTaylorCoeff] using cm_mark_taylor_norm p (algebraMap ℚ K)
      (fun _ => (1 : ℚ)) 0 k 0 (A := 1) (B := 1) (R := 0) zero_le_one zero_le_one le_rfl
      (fun _ => by simp) (by simp)
  rw [div_eq_mul_inv,norm_mul,norm_pow,mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) h (norm_nonneg _)
    (pow_nonneg ((norm_nonneg _).trans hz) _)

theorem cm_mark_chi_axis (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (ξ : MarkIndex I J) (axis : Fin d)
    (S : Finset (Fin d → ℕ)) (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (z : K) (hsign : z = x (.inl ξ) ∨ z = -x (.inl ξ)) (hx : ‖x (.inl ξ)‖ ≤ B) :
    CMMarkWeighted c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      (fun r : ↥S => ∑ i, r.val i) 0 0 1 1 1 (B * (p : ℝ)) (cmJetMatrix S (cmMarkChiAxis axis z)) := by
  have hB := (norm_nonneg _).trans hx
  have hz : ‖z‖ ≤ B := by rcases hsign with e|e <;> simpa [e] using hx
  obtain ⟨q,hq,hi,eq⟩ := cm_chi_polynomial σ x ξ z hsign
  apply cm_mark_weighted_jet S hS _ zero_le_one (by positivity)
  intro t _
  simp only [cmMarkChiAxis,one_mul,zero_add]
  by_cases ht : t = Pi.single axis (t axis)
  · rw [ite_eq_left ht,cm_chi_sum axis t ht,← eq]
    exact cm_chi_power c _ R ξ q hq hi _ (cm_chi_norm p _ (by rw [eq]; exact hz) _)
  rw [ite_eq_right ht]
  exact cm_mark_zero_entry (by positivity)

theorem cm_mark_chi_axis_error {δ : ℝ} (axis : Fin d)
    (S : Finset (Fin d → ℕ)) (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (z : K) (hz : ‖z‖ ≤ B) (hδ : 0 ≤ δ) :
    CMJetError (fun r : ↥S => ∑ i, r.val i) 1 (B * (p : ℝ)) δ
      (cmJetMatrix S (cmMarkChiAxis axis z)) (cmJetMatrix S (cmMarkChiAxis axis z)) := by
  have hB := (norm_nonneg _).trans hz
  have b : ∀ t ∈ S, ‖cmMarkChiAxis axis z t‖ ≤ 1 * (B * (p : ℝ))^(∑ i, t i) := by
    intro t _
    rw [cmMarkChiAxis,one_mul]
    by_cases ht : t = Pi.single axis (t axis)
    · rw [ite_eq_left ht,cm_chi_sum axis t ht]
      exact cm_chi_norm p z hz _
    rw [ite_eq_right ht,norm_zero]
    positivity
  refine cm_mark_jet_error S hS _ _ zero_le_one (by positivity) hδ b b ?_
  intro t _
  rw [sub_self,norm_zero]
  positivity

theorem cm_mark_chi_axis_unit {δ : ℝ} (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (ξ : MarkIndex I J) (axis : Fin d)
    (S : Finset (Fin d → ℕ)) (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (z : K) (hsign : z = x (.inl ξ) ∨ z = -x (.inl ξ)) (hx : ‖x (.inl ξ)‖ ≤ B)
    (hδ : 0 ≤ δ) :
    CMUnitJet c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      (fun r : ↥S => ∑ i, r.val i) (B * (p : ℝ)) δ
      (cmJetMatrix S (cmMarkChiAxis axis z)) (cmJetMatrix S (cmMarkChiAxis axis z)) := by
  refine ⟨cm_mark_chi_axis p c σ x R ξ axis S hS z hsign hx,
    cm_mark_chi_axis_error p axis S hS z ?_ hδ⟩
  rcases hsign with e|e
  · exact e.symm ▸ hx
  · rw [e,norm_neg]
    exact hx

end Q484.Signed

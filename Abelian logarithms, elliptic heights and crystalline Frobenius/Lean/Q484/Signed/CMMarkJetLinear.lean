import Q484.HeightGrid.MarkConstant

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField
open scoped Classical

variable {F I J K : Type} [Field F] [NumberField F] [NormedField K]
    {base N factor cut u v d : ℕ} {A B : ℝ}

private noncomputable def cmJetTerm (ξ : MarkIndex I J) (q : MvPolynomial (MarkParam I J) F) :
    MarkSeries I J F Unit where
  terms h := if h = 0 then {()} else ∅
  jet _ _ := q
  index _ _ _ := .inl ξ

theorem cm_mark_jet_term (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (ξ : MarkIndex I J) (q : MvPolynomial (MarkParam I J) F)
    (hq : q.totalDegree ≤ d) (hu : u ≤ d) (hv : v ≤ d)
    (hd : clearsGrid (base^u*N^v) q) (ha : ‖φ q‖ ≤ A) :
    MatrixExpansion c φ R base N factor cut d 0 A (Matrix.of fun _ _ : Unit => φ q) := by
  have layer (h : ℕ) : (cmJetTerm ξ q).layer c h = if h = 0 then q else 0 := by
    by_cases e : h = 0
    · subst h
      simp [MarkSeries.layer,markedLayer,cmJetTerm]
    · simp [MarkSeries.layer,markedLayer,cmJetTerm,e]
  have zero (h : ℕ) (b : Unit) (hb : b ∈ (cmJetTerm ξ q).terms h) : h = 0 := by
    by_contra e
    simp [cmJetTerm,e] at hb
  refine ⟨Unit,fun _ _ => cmJetTerm ξ q,?_,?_,?_,?_,?_⟩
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
    simpa [cmJetTerm] using ha
  · exact fun _ _ _ _ _ _ => hq
  · intro i j h _ b hb
    have e := zero h b hb
    subst h
    refine ⟨[],0,u,v,by simp,by simp,le_rfl,by simpa using hu,by simpa using hv,?_⟩
    simpa [MarkSeries.term,cmJetTerm] using hd

theorem cm_mark_jet_linear (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (ξ : MarkIndex I J) (hx : ‖x (.inl ξ)‖ ≤ A) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 1 0 A
      (Matrix.of fun _ _ : Unit => x (.inl ξ)) := by
  have h := cm_mark_jet_term (base := base) (N := N) (factor := factor) (cut := cut)
    (u := 0) (v := 0) (d := 1) (A := A) c ((eval x).comp (MvPolynomial.map σ)) R ξ
    (X (.inl ξ)) (by simp) (by decide) (by decide) ⟨X (.inl ξ),by simp⟩ (by simpa using hx)
  simpa using h

private theorem cm_mark_clears_linear {V : Type} (ξ : V) (a : F) (m : ℕ)
    (hd : ∃ z : 𝓞 F, (m : F)*a = algebraMap (𝓞 F) F z) :
    clearsGrid m (C a * X ξ : MvPolynomial V F) := by
  obtain ⟨z,hz⟩ := hd
  refine ⟨C z * X ξ,?_⟩
  rw [← mul_assoc,← map_mul,hz,map_mul,map_C,map_X]

private theorem cm_mark_eval_linear {V : Type} (ξ : V) (σ : F →+* K) (x : V → K) (a : F) :
    ((eval x).comp (MvPolynomial.map σ)) (C a * X ξ) = σ a * x ξ := by
  rw [RingHom.comp_apply,map_mul,map_C,map_X,map_mul,eval_C,eval_X]

private theorem cm_mark_linear_degree {V : Type} (ξ : V) (a : F) :
    (C a * X ξ : MvPolynomial V F).totalDegree ≤ 1 := by
  exact (totalDegree_mul _ _).trans (by simp)

theorem cm_mark_jet_linear_mul (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (ξ : MarkIndex I J) (a : F)
    (hx : ‖x (.inl ξ)‖ ≤ A) (ha : ‖σ a‖ ≤ B)
    (hd : ∃ z : 𝓞 F, ((base^u*N^v : ℕ) : F)*a = algebraMap (𝓞 F) F z)
    (hu : u ≤ 1) (hv : v ≤ 1) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 1 0 (B*A)
      (Matrix.of fun _ _ : Unit => σ a * x (.inl ξ)) := by
  rw [← cm_mark_eval_linear (.inl ξ) σ x a]
  refine cm_mark_jet_term c _ R ξ _ (cm_mark_linear_degree _ _) hu hv
    (cm_mark_clears_linear _ a _ hd) ?_
  rw [cm_mark_eval_linear,norm_mul]
  exact mul_le_mul ha hx (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem cm_mark_jet_linear_nat [IsUltrametricDist K] (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ) (ξ : MarkIndex I J)
    (n : ℕ) (hx : ‖x (.inl ξ)‖ ≤ A) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 1 0 A
      (Matrix.of fun _ _ : Unit => (n : K) * x (.inl ξ)) := by
  have hn : ‖σ (n : F)‖ ≤ 1 := by
    rw [map_natCast]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))
  simpa only [one_mul,map_natCast] using
    cm_mark_jet_linear_mul (base := base) (N := N) (factor := factor) (cut := cut)
      (u := 0) (v := 0) c σ x R ξ (n : F) hx hn ⟨n,by simp⟩ (by decide) (by decide)

end Q484.Signed

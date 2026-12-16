import Q484.Signed.CMMarkTaylor
import Q484.Signed.CMMarkCommon

namespace Q484.Signed
open MvPolynomial NumberField Q484.Crystal Q484.HeightGrid
variable {I J F V : Type} [Field F] [NumberField F]
    {K : V → Type} [∀ w, NormedField (K w)]
    [∀ w, CompleteSpace (K w)] [∀ w, IsUltrametricDist (K w)]
    {L base N factor cut d j u v k : ℕ}

theorem CMCommonExpansion.cmTaylor (ξ : MarkIndex I J) (a : Fin (L+1) → F)
    (c : I → F) (σ : ∀ w, F →+* K w) (x : ∀ w, MarkParam I J → K w)
    (A : V → ℝ)
    (hint : ∀ i : Fin (L+1), ∃ z : 𝓞 F,
      ((base^(i.val+u) * i.val.factorial * k.factorial * N^(i.val+v) : ℕ) : F) *
        a i = algebraMap (𝓞 F) F z)
    (hu : u ≤ d+j) (hv : v ≤ d+j) (hk : k ≤ j) (hf : 1 ≤ factor)
    (ha : ∀ w i, ‖σ w (a i) * x w (.inl ξ)^i.val‖ ≤ A w * (1/2 : ℝ)^i.val) :
    CMCommonExpansion c (fun w => (eval (x w)).comp (MvPolynomial.map (σ w)))
      base N factor cut d j A
      (fun w => Matrix.of fun (_ _ : Unit) => ∑ i, σ w (a i) * x w (.inl ξ)^i.val) := by
  refine ⟨_, fun _ _ => cmTaylorSeries ξ a, ?_, ?_, ?_, ?_⟩
  · intro w s t
    refine (hasSum_sum (s := Finset.univ) (fun (i : Fin (L+1)) _ =>
      hasSum_ite_eq i.val (σ w (a i) * x w (.inl ξ) ^ i.val))).congr_fun ?_
    intro h
    simp only [MarkSeries.layer, markedLayer, cmTaylorSeries, smallCoordinate,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_sum,
      RingHom.comp_apply, map_mul, map_pow, map_C, map_X, eval_X, eval_C]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val = h
    · simp [hi]
    · simp [hi, Ne.symm hi]
  · intro w s t h
    have hA : 0 ≤ A w := by simpa using (norm_nonneg _).trans (ha w 0)
    simp only [MarkSeries.layer, markedLayer, cmTaylorSeries, smallCoordinate,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_sum,
      RingHom.comp_apply, map_mul, map_pow, map_C, map_X, eval_X, eval_C]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hA (by positivity)) ?_
    intro i hi
    have hh : i.val = h := (Finset.mem_filter.mp hi).2
    subst h
    exact ha w i
  · intro s t h _ i _
    simp [cmTaylorSeries]
  · intro s t h _ i hi
    have hh : i.val = h := (Finset.mem_filter.mp hi).2
    subst h
    obtain ⟨z,hz⟩ := hint i
    have hp : clearsGrid (base^(i.val+u)*i.val.factorial*k.factorial*N^(i.val+v))
        (C (a i) : MvPolynomial (MarkParam I J) F) :=
      ⟨C z, by rw [← map_mul, hz, map_C]⟩
    have hx : clearsGrid 1 (X (.inl ξ) : MvPolynomial (MarkParam I J) F) :=
      ⟨X (.inl ξ), by simp⟩
    have H := hp.mul (hx.pow i.val)
    simp only [one_pow, mul_one] at H
    by_cases hzero : i.val = 0
    · refine ⟨[], k, i.val+u, i.val+v, by simp, by simp, hk, by omega, by omega, ?_⟩
      simpa [MarkSeries.term, cmTaylorSeries, smallCoordinate, hzero] using H
    · refine ⟨[i.val], k, i.val+u, i.val+v, by intro q hq; rw [List.mem_singleton.mp hq]; exact Nat.pos_of_ne_zero hzero, by simp, hk,
        by omega, by omega, ?_⟩
      simp only [MarkSeries.term, cmTaylorSeries, smallCoordinate, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.length_cons, List.length_nil, Nat.factorial_one, mul_one]
      apply H.dvd
      obtain ⟨r,hr⟩ := Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left i.val hf)
      refine ⟨r, ?_⟩
      rw [hr]
      ac_rfl

end Q484.Signed

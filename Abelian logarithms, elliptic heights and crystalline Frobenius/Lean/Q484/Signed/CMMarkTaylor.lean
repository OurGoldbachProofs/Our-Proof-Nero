import Q484.HeightGrid.MarkInverseMatrix

namespace Q484.HeightGrid
open MvPolynomial NumberField Q484.Crystal
noncomputable section
variable {I J F K : Type} [Field F] [NumberField F] [NormedField K] [IsUltrametricDist K]
variable {L base N factor cut d j u v k : ℕ}

def cmTaylorSeries (ξ : MarkIndex I J) (a : Fin (L+1) → F) :
    MarkSeries I J F (Fin (L+1)) where
  terms h := Finset.univ.filter fun i => i.val = h
  jet _ i := C (a i)
  index _ _ _ := .inl ξ

theorem MatrixExpansion.cmTaylor (ξ : MarkIndex I J) (a : Fin (L+1) → F)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (A : ℝ)
    (hint : ∀ i : Fin (L+1), ∃ z : 𝓞 F,
      ((base^(i.val+u) * i.val.factorial * k.factorial * N^(i.val+v) : ℕ) : F) *
        a i = algebraMap (𝓞 F) F z)
    (hu : u ≤ d+j) (hv : v ≤ d+j) (hk : k ≤ j) (hf : 1 ≤ factor)
    (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (ha : ∀ i, ‖σ (a i)‖ * R (.inl ξ)^i.val ≤ A) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut d j A
      (Matrix.of fun (_ _ : Unit) => ∑ i, σ (a i) * x (.inl ξ) ^ i.val) := by
  have hA := (mul_nonneg (norm_nonneg _) (pow_nonneg (hR _) _)).trans (ha 0)
  have hj (h : ℕ) (i : Fin (L+1)) (hi : i ∈ (cmTaylorSeries ξ a).terms h) :
      ‖((eval x).comp (MvPolynomial.map σ)) ((cmTaylorSeries ξ a).jet h i)‖ *
        ∏ l, R ((cmTaylorSeries ξ a).index h i l) ≤ A := by
    have hh : i.val = h := (Finset.mem_filter.mp hi).2
    subst h
    simpa [cmTaylorSeries] using ha i
  refine ⟨_, fun _ _ => cmTaylorSeries ξ a, ?_, ?_, fun _ _ => hj, ?_, ?_⟩
  · intro s t
    refine (hasSum_sum (s := Finset.univ) (fun (i : Fin (L+1)) _ =>
      hasSum_ite_eq i.val (σ (a i) * x (.inl ξ) ^ i.val))).congr_fun ?_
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
  · intro s t h
    unfold MarkSeries.layer
    refine markedLayer_gauss IsUltrametricDist.norm_add_le_max _ _ _ _ _ _ _ hA
      (by norm_num) (fun i l => R ((cmTaylorSeries ξ a).index h i l))
      (fun _ _ => hR _) (hj h) ?_
    intro i _ l
    simpa [cmTaylorSeries, smallCoordinate] using hξ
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

end
end Q484.HeightGrid




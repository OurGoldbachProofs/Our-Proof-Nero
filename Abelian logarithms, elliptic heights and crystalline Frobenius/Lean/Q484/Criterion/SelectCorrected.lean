import Q484.Criterion.CorrectedFrob

namespace Q484.Criterion

variable {U V E I K : Type*} [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem sampleTensorFrob_size (coord : U → V → E →L[ℂ] ℂ)
    (hc : ∀ u v, ‖coord u v‖ ≤ 1) (t : ℕ) (x : E) :
    ‖sampleTensorFrob coord t x‖ ≤
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) * ‖x‖ ^ t := by
  have h := corrected_frob_bound (sampleTensorFrob coord t x) 0
    (b := ‖x‖ ^ t) (by positivity)
  rw [sub_zero] at h
  apply h
  intro j
  change ‖(∏ k : Fin t, coord (j.1 k) (j.2 k) x) - 0‖ ≤ _
  rw [sub_zero, norm_prod]
  calc
    _ ≤ ∏ _ : Fin t, ‖x‖ := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro k _
      exact ((coord (j.1 k) (j.2 k)).le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hc _ _))
    _ = _ := by simp

/-- Single-place trace selection from the original unpowered sample sizes
and kernel errors, allowing the good embeddings to depend on the sample. -/
theorem selectCorrectedTrace (s : Finset I) (good : I → Prop) [DecidablePred good]
    (deg : I → ℝ) (d base localDeg P R B C D cost : ℝ)
    (hd : 0 < d) (hb : 0 < base) (hp : 0 < P) (hr : 2 ≤ R)
    (hw : ∀ i ∈ s, 0 ≤ deg i) (ht : ∑ i ∈ s, deg i = d)
    (htower : (∑ i ∈ s.filter good, deg i) * base = localDeg * d)
    (hsmall : R ^ (-C) * base < localDeg) (hcost : cost ≤ P * R ^ (B - 1))
    (emb : I → K → ℂ) (coset : Set K)
    (select : ∀ r : I → ℝ, cost < ∑ i ∈ s, deg i / d * r i →
      ∃ a ∈ coset, ∀ i ∈ s, ‖emb i a‖ ≤ (2 : ℝ) ^ r i)
    (coord : U → V → E →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (t : ℕ) (X Y : I → E) {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (he : ∀ i ∈ s.filter good, ‖X i - Y i‖ ≤ δ)
    (bad : (∑ i ∈ s.filter (fun j => ¬ good j),
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) * ‖X i‖ ^ t) ≤
      (2 : ℝ) ^ (P * R ^ (B - 1)))
    (budget : (∑ i ∈ s.filter good,
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (t * δ * (‖X i‖ + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) :
    ∃ a ∈ coset, ‖(∑ i ∈ s, emb i a • sampleTensorFrob coord t (X i)) -
      ∑ i ∈ s.filter good, emb i a • sampleTensorFrob coord t (Y i)‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) := by
  exact selectTrace s good deg d base localDeg P R B C D cost hd hb hp hr hw ht
    htower hsmall hcost emb coset select (fun i => sampleTensorFrob coord t (X i))
    (fun i => sampleTensorFrob coord t (Y i))
    ((Finset.sum_le_sum (fun i _ => sampleTensorFrob_size coord hc t (X i))).trans bad)
    (corrected_frob_trace_error s good coord hc t X Y hd0 hd1 he P R B D budget)

end Q484.Criterion

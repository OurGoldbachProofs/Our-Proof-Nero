import Q484.Tensor.ProbeWire

namespace Q484.Tensor

variable {X J : Type}

theorem probe_loss_mono (d m : X → X → ℝ) {s t : Finset X} {n k : ℕ}
    (hst : s ⊆ t) (hnk : n ≤ k) (hm : ∀ x ∈ t, ∀ y ∈ t, m x y ≤ d x y) :
    probeWeight s n d - probeWeight s n m ≤ probeWeight t k d - probeWeight t k m := by
  simp only [probeWeight, ← mul_sub, ← Finset.sum_sub_distrib]
  have hrow (x : X) (hx : x ∈ t) :
      (∑ y ∈ s, (d x y - m x y)) ≤ ∑ y ∈ t, (d x y - m x y) :=
    Finset.sum_le_sum_of_subset_of_nonneg hst (fun y hy _ => sub_nonneg.mpr (hm x hx y hy))
  refine mul_le_mul (Nat.cast_le.mpr hnk) ?_ ?_ (Nat.cast_nonneg _)
  · refine (Finset.sum_le_sum (fun x hx => hrow x (hst hx))).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hst fun x hx _ =>
      Finset.sum_nonneg fun y hy => sub_nonneg.mpr (hm x hx y hy)
  · exact Finset.sum_nonneg fun x hx =>
      Finset.sum_nonneg fun y hy => sub_nonneg.mpr (hm x (hst hx) y (hst hy))

theorem probe_merge (D : Finset J) (s : J → Finset X) (n : J → ℕ) :
    ∃ (t : Finset X) (k : ℕ), ∀ j ∈ D, s j ⊆ t ∧ n j ≤ k ∧
      ∀ d m : X → X → ℝ, (∀ x ∈ t, ∀ y ∈ t, m x y ≤ d x y) →
        probeWeight (s j) (n j) d - probeWeight (s j) (n j) m ≤
          probeWeight t k d - probeWeight t k m := by
  classical
  refine ⟨D.biUnion s, D.sup n, ?_⟩
  intro j hj
  have hs : s j ⊆ D.biUnion s := fun x hx => Finset.mem_biUnion.mpr ⟨j,hj,hx⟩
  have hn : n j ≤ D.sup n := Finset.le_sup hj
  exact ⟨hs, hn, fun d m => probe_loss_mono d m hs hn⟩

theorem probe_merge_bound (D : Finset J) (s : J → Finset X) (n : J → ℕ)
    (d : X → X → ℝ) (C : ℝ) (P : (X → X → ℝ) → Prop)
    (h : ∀ (t : Finset X) (k : ℕ), ∃ m, P m ∧
      (∀ x ∈ t, ∀ y ∈ t, m x y ≤ d x y) ∧
      probeWeight t k d - probeWeight t k m ≤ C) :
    ∃ m, P m ∧ ∀ j ∈ D, (∀ x ∈ s j, ∀ y ∈ s j, m x y ≤ d x y) ∧
      probeWeight (s j) (n j) d - probeWeight (s j) (n j) m ≤ C := by
  obtain ⟨t,k,ht⟩ := probe_merge D s n
  obtain ⟨m,hP,hm,hC⟩ := h t k
  refine ⟨m,hP,?_⟩
  intro j hj
  obtain ⟨hs,_,hl⟩ := ht j hj
  exact ⟨fun x hx y hy => hm x (hs hx) y (hs hy), (hl d m hm).trans hC⟩

end Q484.Tensor

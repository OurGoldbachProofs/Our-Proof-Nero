import Q484.Mixed.SeriesClosure
import Q484.Mixed.WaveTransport

namespace Q484.Mixed
open MvPolynomial Filter Topology Q484.Local

theorem wave_closure {F L V X : Type} [Field F] [NormedField L]
    (C : Subfield L) (hc : IsClosed (C : Set L))
    (σ : F →+* L) (hσ : ∀ b, σ b ∈ C) (x : V → L) (hx : ∀ i, x i ∈ C)
    (raw : ℕ → Matrix X X (MvPolynomial V F)) (π : Equiv.Perm X)
    (original : Matrix X X L) (B : ℝ)
    (h : ∀ n : ℕ, ∀ i j, ‖(original - ((waveShear π (raw n)).map
        (MvPolynomial.map σ)).map (eval x)) i j‖ ≤ B * (1/2 : ℝ)^(n+1)) :
    ∀ i j, original i j ∈ C := by
  intro i j
  have ht : Tendsto (fun n : ℕ => B * (1/2 : ℝ)^(n+1)) atTop (𝓝 0) := by
    have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)
    simpa only [pow_succ, mul_zero, zero_mul] using
      ((hg.mul_const (1/2 : ℝ)).const_mul B)
  change original i j ∈ (C : Set L)
  rw [← hc.closure_eq]
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨_, polynomial_eval_mem C σ hσ x hx ((waveShear π (raw n)) i j), ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (h n i j) hn

theorem wave_restrict {F L V G D : Type} [Field F] [NormedField L]
    (C : Subfield L) (hc : IsClosed (C : Set L))
    (σ : F →+* C) (x : V → C)
    (raw : ℕ → Matrix (G × D) (G × D) (MvPolynomial V F)) (π : Equiv.Perm (G × D))
    (original : Matrix (G × D) (G × D) L) (B : ℝ) (extra : ℕ)
    (h : ∀ n : ℕ, (∀ i j, i.1 ≠ j.1 → raw n i j = 0) ∧
      (∀ i j, (π i).1 ≠ (π j).1 → original i j = 0) ∧
      ∀ i j, (raw n i j).totalDegree ≤ n + extra ∧
        ‖(original - ((waveShear π (raw n)).map
          (MvPolynomial.map (C.subtype.comp σ))).map (eval (C.subtype ∘ x))) i j‖ ≤
          B * (1/2 : ℝ)^(n+1) ∧ ‖original i j‖ ≤ B) :
    ∃ M : Matrix (G × D) (G × D) C, M.map C.subtype = original ∧
    ∀ n : ℕ, (∀ i j, i.1 ≠ j.1 → raw n i j = 0) ∧
      (∀ i j, (π i).1 ≠ (π j).1 → M i j = 0) ∧
      ∀ i j, (raw n i j).totalDegree ≤ n + extra ∧
        ‖(M - ((waveShear π (raw n)).map (MvPolynomial.map σ)).map (eval x)) i j‖ ≤
          B * (1/2 : ℝ)^(n+1) ∧ ‖M i j‖ ≤ B := by
  have ho := wave_closure C hc (C.subtype.comp σ) (fun b => (σ b).property)
    (C.subtype ∘ x) (fun i => (x i).property) raw π original B
    (fun n i j => ((h n).2.2 i j).2.1)
  let M : Matrix (G × D) (G × D) C := Matrix.of fun i j => ⟨original i j, ho i j⟩
  have hm : M.map C.subtype = original := rfl
  refine ⟨M, hm, ?_⟩
  intro n
  exact wave_transport C.subtype (fun _ _ => rfl) (raw n) π σ x M rfl rfl hm (h n)

end Q484.Mixed



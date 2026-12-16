import Q473Plus.Effect.PairRank

namespace Q473Plus.Effect.Coleman
open Module Q473.Polar
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℚ V] [FiniteDimensional ℚ V]

theorem large_ball (L : AddSubgroup V) [Module.Finite ℤ L] :
    ∃ B : ℝ, finrank ℤ L ≤ finrank ℚ (shortSpan L B) := by
  obtain ⟨E⟩ := finite_coords L (n := finrank ℤ L) rfl
  let b := (Pi.basisFun ℤ _).map E.toIntLinearEquiv
  let B := ∑ i, ‖(b i : V)‖
  refine ⟨B,?_⟩
  rw [← lattice_span_rank L]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  intro x hx
  let y : L := ⟨x,hx⟩
  have eq := congrArg L.subtype (b.sum_repr y)
  rw [map_sum] at eq
  change x ∈ shortSpan L B
  rw [show x = ∑ i, L.subtype (b.repr y i • b i) from eq.symm]
  apply Submodule.sum_mem
  intro i _
  rw [map_zsmul]
  apply (shortSpan L B).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨(b i).property,Finset.single_le_sum
    (f := fun t => ‖(b t : V)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)⟩

theorem integral_minima (L : AddSubgroup V) [Module.Finite ℤ L]
    (integer : ∀ x ∈ L, ∃ n : ℕ, ‖x‖^2 = n) :
    ∃ μ : ℕ → ℝ, ∀ k, 0 < k → k ≤ finrank ℤ L →
      k ≤ finrank ℚ (shortSpan L (μ k)) ∧
      ∀ r : ℝ, k ≤ finrank ℚ (shortSpan L r) → μ k ≤ r := by
  classical
  obtain ⟨B,hB⟩ := large_ball L
  let P := fun k n : ℕ => min k (finrank ℤ L) ≤ finrank ℚ (shortSpan L (Real.sqrt n))
  have ex (k : ℕ) : ∃ n, P k n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (B^2)
    refine ⟨n,(min_le_right _ _).trans (hB.trans (Submodule.finrank_mono ?_))⟩
    apply Submodule.span_mono
    exact fun x hx => ⟨hx.1,Real.le_sqrt_of_sq_le (by
      have h : ‖x‖ ≤ B := hx.2
      nlinarith [norm_nonneg x])⟩
  refine ⟨fun k => Real.sqrt (Nat.find (ex k)),?_⟩
  intro k hk le
  have spec : P k (Nat.find (ex k)) := Nat.find_spec (ex k)
  unfold P at spec
  refine ⟨(le_min le_rfl le).trans spec,?_⟩
  intro r hr
  have nonneg : 0 ≤ r := by
    by_contra! h
    have empty : {x : V | x ∈ L ∧ ‖x‖ ≤ r} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => h.not_ge ((norm_nonneg x).trans hx.2)
    have zero : shortSpan L r = ⊥ := by
      unfold shortSpan
      rw [empty,Submodule.span_empty]
    rw [zero] at hr
    exact hk.not_ge (by simpa using hr)
  have hf : P k ⌊r^2⌋₊ := by
    unfold P
    rw [min_eq_left le]
    apply hr.trans
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    intro x hx
    obtain ⟨n,hn⟩ := integer x hx.1
    have le' : (n : ℝ) ≤ r^2 := hn ▸ pow_le_pow_left₀ (norm_nonneg x) hx.2 2
    refine ⟨hx.1,Real.le_sqrt_of_sq_le ?_⟩
    rw [hn]
    exact_mod_cast Nat.le_floor le'
  apply Real.sqrt_le_iff.mpr
  refine ⟨nonneg,le_trans ?_ (Nat.floor_le (sq_nonneg r))⟩
  exact_mod_cast Nat.find_min' (ex k) hf

end Q473Plus.Effect.Coleman

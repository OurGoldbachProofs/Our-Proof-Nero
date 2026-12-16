import Q473Plus.Exact.Minors

namespace Q473Plus.Exact
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [Module ℤ_[p] V] [TopologicalSpace V] [ContinuousSMul ℚ_[p] V]
    {S I J : Type*} [Finite S] [Fintype I] [Finite J]

theorem phaseSpanStable (phase : ℕ → S) (v : S → J → I → V)
    (e : ℕ → I → ℤ) (r : I → ℚ) (b : S → I → ℚ) (hr : ∀ i, 0 ≤ r i)
    (law : ∀ᶠ n in atTop, ∀ i, (e n i : ℚ) = r i * 2^n + b (phase n) i)
    (L : ℕ → Submodule ℤ_[p] V)
    (gen : ∀ᶠ n in atTop, L n = Submodule.span ℤ_[p]
      (Set.range fun j => ∑ i, (p : ℚ_[p]) ^ (e n i) • v (phase n) j i))
    (U : Submodule ℤ_[p] V) (hu : (U : Set V) ∈ 𝓝 (0 : V))
    (inside : ∀ᶠ n in atTop, U ≤ L n) :
    ∃ F : S → Submodule ℤ_[p] V, ∀ᶠ n in atTop, L n = F (phase n) := by
  classical
  have small (s : S) (j : J) (i : I) :
      ∀ᶠ n in atTop, phase n = s → 0 < r i →
        (p : ℚ_[p]) ^ (e n i) • v s j i ∈ U := by
    by_cases h : 0 < r i
    · have ht : Tendsto (fun k : ℕ => (p : ℚ_[p])^k • v s j i) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          (show ‖(p : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)).smul
            (tendsto_const_nhds (x := v s j i))
      obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually hu)
      filter_upwards [law, compareExponents h (K : ℚ) (b s i)] with n hn hc he _
      have eq := hn i
      rw [he] at eq
      have bound : (K : ℤ) ≤ e n i := by
        have hq : (K : ℚ) ≤ (e n i : ℚ) := by linarith
        exact_mod_cast hq
      have hv := hK (e n i).toNat (by omega)
      rw [← Int.toNat_of_nonneg (show 0 ≤ e n i by omega), zpow_natCast]
      exact hv
    · exact Eventually.of_forall fun _ _ h' => (h h').elim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (law.and (gen.and (inside.and
    (eventually_all.mpr fun s => eventually_all.mpr fun j => eventually_all.mpr (small s j)))))
  have incl (n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) (he : phase n = phase m) :
      L n ≤ L m := by
    rw [(hN n hn).2.1, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    have mem : (∑ i, (p : ℚ_[p]) ^ (e m i) • v (phase m) j i) ∈ L m := by
      rw [(hN m hm).2.1]
      exact Submodule.subset_span ⟨j,rfl⟩
    refine (L m).sub_mem_iff_left mem |>.mp ?_
    rw [← Finset.sum_sub_distrib, he]
    apply (hN m hm).2.2.1
    refine U.sum_mem fun i _ => ?_
    rcases (hr i).eq_or_lt with hz | hp
    · have a := (hN n hn).1 i
      have b' := (hN m hm).1 i
      rw [he, ← hz, zero_mul] at a
      rw [← hz, zero_mul] at b'
      have eq : e n i = e m i := by exact_mod_cast a.trans b'.symm
      rw [eq,sub_self]
      exact U.zero_mem
    · exact U.sub_mem ((hN n hn).2.2.2 _ j i he hp) ((hN m hm).2.2.2 _ j i rfl hp)
  have unique (s : S) : ∃ T : Submodule ℤ_[p] V, ∀ n ≥ N, phase n = s → L n = T := by
    by_cases h : ∃ m ≥ N, phase m = s
    · obtain ⟨m,hm,rfl⟩ := h
      exact ⟨L m,fun n hn he => le_antisymm (incl n m hn hm he) (incl m n hm hn he.symm)⟩
    · exact ⟨⊥,fun n hn he => (h ⟨n,hn,he⟩).elim⟩
  choose F hf using unique
  exact ⟨F,eventually_atTop.mpr ⟨N,fun n hn => hf _ n hn rfl⟩⟩

end Q473Plus.Exact

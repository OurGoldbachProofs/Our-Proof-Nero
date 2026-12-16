import Q473Plus.Exact.Phase
namespace Q473Plus
open Filter Exact

theorem active_minimum {I S : Type*} [Finite S] [Finite I]
    (phase : ℕ → S) (D : ℕ → I → ℤ) (ρ : I → ℚ) (β : S → I → ℚ)
    (depth : ∀ᶠ n in atTop, ∀ k, (D n k : ℚ) = ρ k * 2^n + β (phase n) k)
    (T : Finset I) (ht : T.Nonempty) :
    ∃ c : S → ℚ, ∀ᶠ n in atTop,
      (↑(T.inf' ht (D n)) : ℚ) = T.inf' ht ρ * 2^n + c (phase n) := by
  have h : ∀ᶠ n in atTop, ∃ i ∈ T,
      (↑(T.inf' ht (D n)) : ℚ) = ρ i * 2^n + β (phase n) i ∧
      ∀ j ∈ T, (↑(T.inf' ht (D n)) : ℚ) ≤ ρ j * 2^n + β (phase n) j := by
    filter_upwards [depth] with n hn
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' ht (D n)
    refine ⟨i,hi,by rw [he,hn],?_⟩
    intro j hj
    rw [← hn j]
    exact_mod_cast Finset.inf'_le (D n) hj
  obtain ⟨i,hi,he⟩ := phaseMinimum phase (fun _ => T) (fun _ => ht)
    (fun _ => ρ) β (fun n => ↑(T.inf' ht (D n))) h
  refine ⟨fun s => β s (i s),?_⟩
  filter_upwards [he] with n hn
  have eq : ρ (i (phase n)) = T.inf' ht ρ :=
    le_antisymm (Finset.le_inf' ht _ (hi _).2) (Finset.inf'_le _ (hi _).1)
  exact hn.trans (by rw [eq])

theorem phase_refinement {S : Type*} (u : ℕ → S) (q : ℕ) (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, u (n+q) = u n) (I : Type*) (β : I → ℕ → ℚ)
    (per : ∀ i, Function.Periodic (β i) q) :
    ∃ (phase : ℕ → S × Fin q) (b : S × Fin q → I → ℚ),
      (∀ᶠ n in atTop, phase (n+q) = phase n) ∧
      (∀ n, (phase n).1 = u n) ∧ ∀ n i, b (phase n) i = β i n := by
  refine ⟨fun n => (u n,⟨n%q,Nat.mod_lt _ hq⟩), fun t i => β i t.2.val,
    ?_,fun _ => rfl,?_⟩
  · filter_upwards [cycle] with n hn
    exact Prod.ext hn (Fin.ext (Nat.add_mod_right n q))
  · intro n i
    change β i (n%q) = β i n
    exact ((per i).nat_mul (n/q) (n%q)).symm.trans
      (congrArg (β i) (by simpa only [Nat.cast_id, mul_comm] using Nat.mod_add_div n q))

end Q473Plus


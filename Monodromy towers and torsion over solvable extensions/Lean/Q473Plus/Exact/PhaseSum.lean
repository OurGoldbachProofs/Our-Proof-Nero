import Q473Plus.Exact.Cancellation

namespace Q473Plus.Exact
open Filter
open scoped Classical

theorem phaseSum {p : ℕ} [Fact p.Prime] {I : Type*} (t : Finset I)
    (a : I → ℚ_[p]) (e : ℕ → I → ℤ) (r b : I → ℚ) (P : ℕ → Prop)
    (N : ℕ) (hN : P N)
    (law : ∀ n, P n → ∀ i ∈ t, (e n i : ℚ) = r i * 2^n + b i) :
    (∀ n, P n → (∑ i ∈ t, a i * (p : ℚ_[p]) ^ e n i) = 0) ∨
    ∃ s ∈ t.image r, ∃ c : ℚ, ∀ᶠ n in atTop, P n →
      (∑ i ∈ t, a i * (p : ℚ_[p]) ^ e n i) ≠ 0 ∧
      ((∑ i ∈ t, a i * (p : ℚ_[p]) ^ e n i).valuation : ℚ) = s*2^n+c := by
  let A := fun i => a i * (p : ℚ_[p]) ^ e N i
  let S := (t.image r).filter (fun s => combined t r A s ≠ 0)
  let w := fun (n : ℕ) (s : ℚ) => (s * 2^n - s * 2^N).num
  have same (n : ℕ) (hn : P n) (i : I) (hi : i ∈ t) :
      e n i - e N i = w n (r i) := by
    have eq : r i * 2^n - r i * 2^N = ((e n i - e N i : ℤ) : ℚ) := by
      rw [Int.cast_sub,law n hn i hi,law N hN i hi]
      ring
    unfold w
    rw [eq,Rat.num_intCast]
  have collect (n : ℕ) (hn : P n) :
      (∑ i ∈ t, a i * (p : ℚ_[p]) ^ e n i) =
        ∑ s ∈ S, combined t r A s * (p : ℚ_[p]) ^ w n s := by
    have pn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    refine Eq.trans ?_ (collectSlopes t r A (fun i => e n i - e N i) (w n) (same n hn))
    apply Finset.sum_congr rfl
    intro i hi
    unfold A
    rw [mul_assoc,← zpow_add₀ pn,show e N i + (e n i - e N i) = e n i by omega]
  by_cases h : S.Nonempty
  · right
    have nz : ∀ s ∈ S, combined t r A s ≠ 0 := fun _ hs => (Finset.mem_filter.mp hs).2
    refine ⟨S.min' h,(Finset.mem_filter.mp (S.min'_mem h)).1, - (S.min' h * 2^N) +
      ((combined t r A (S.min' h)).valuation : ℚ),?_⟩
    have weight : ∀ n, P n → ∀ s ∈ S, (w n s : ℚ) = s*2^n + -(s*2^N) := by
      intro n hn s hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
      rw [← same n hn i hi,Int.cast_sub,law n hn i hi,law N hN i hi]
      ring
    filter_upwards [survivingSlope S h (combined t r A) nz P w (fun s => -(s*2^N)) weight]
      with n hn hp
    rw [collect n hp]
    exact hn hp
  · left
    intro n hn
    rw [collect n hn,Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]

end Q473Plus.Exact

import Q473Plus.Exact.MinorLaw

namespace Q473Plus.Exact
open Filter
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]

def realizesMinimum (f : I → ℚ_[p]) (d : ℚ) : Prop :=
  (∃ i, f i ≠ 0 ∧ ((f i).valuation : ℚ) = d) ∧
    ∀ j, f j ≠ 0 → d ≤ ((f j).valuation : ℚ)

theorem minimumDichotomy (f : I → ℕ → ℚ_[p]) (P : ℕ → Prop)
    (occurs : ∃ i n, P n ∧ f i n ≠ 0)
    (cases : ∀ i, (∀ n, P n → f i n = 0) ∨
      ∃ (s c : ℚ), ∀ᶠ n in atTop, P n →
        f i n ≠ 0 ∧ ((f i n).valuation : ℚ) = s*2^n+c) :
    ∃ (s c : ℚ), ∀ᶠ n in atTop, P n → realizesMinimum (fun i => f i n) (s*2^n+c) := by
  let active := fun i => ∃ n, P n ∧ f i n ≠ 0
  let t := Finset.univ.filter active
  have ht : t.Nonempty := by
    obtain ⟨i,h⟩ := occurs
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have form (i : I) : ∃ (s c : ℚ), ∀ᶠ n in atTop, i ∈ t → P n →
      f i n ≠ 0 ∧ ((f i n).valuation : ℚ) = s*2^n+c := by
    rcases cases i with hz | ⟨s,c,h⟩
    · refine ⟨0,0,Eventually.of_forall fun n hi _ => ?_⟩
      obtain ⟨m,hm,ne⟩ := (Finset.mem_filter.mp hi).2
      exact (ne (hz m hm)).elim
    · exact ⟨s,c,h.mono fun n hn _ => hn⟩
  choose s c h using form
  obtain ⟨i,hi,_,least⟩ := leastExponent t ht s c
  refine ⟨s i,c i,?_⟩
  filter_upwards [eventually_all.mpr h,least] with n hn hl hp
  refine ⟨⟨i,hn i hi hp⟩,?_⟩
  intro j hj
  have mem : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,n,hp,hj⟩
  exact (hl j mem).trans_eq (hn j mem hp).2.symm

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem phaseMinorMinimum (A B : Matrix ι ι ℚ_[p]) (e : ℕ → ι → ℤ)
    (r b : ι → ℚ) (P : ℕ → Prop)
    (law : ∀ n, P n → ∀ i, (e n i : ℚ) = r i * 2^n + b i)
    (occurs : ∃ (row col : κ → ι) (n : ℕ), P n ∧ scaledMinor A B row col e n ≠ 0) :
    ∃ (s c : ℚ), ∀ᶠ n in atTop, P n →
      realizesMinimum (fun q : (κ → ι) × (κ → ι) => scaledMinor A B q.1 q.2 e n)
        (s*2^n+c) := by
  obtain ⟨row,col,N,hN,h⟩ := occurs
  exact minimumDichotomy (fun q : (κ → ι) × (κ → ι) => scaledMinor A B q.1 q.2 e)
    P ⟨(row,col),N,hN,h⟩ (fun q => minorDichotomy A B q.1 q.2 e r b P N hN law)

end Q473Plus.Exact

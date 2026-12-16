import Q473Plus.Exact.Expansion
import Q473Plus.Exact.PhaseSum

namespace Q473Plus.Exact
open Matrix Filter

variable {p : ℕ} [Fact p.Prime] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def scaledMinor (A B : Matrix ι ι ℚ_[p]) (row col : κ → ι)
    (e : ℕ → ι → ℤ) (n : ℕ) : ℚ_[p] :=
  ((A * diagonal (fun i => (p : ℚ_[p]) ^ e n i) * B).submatrix row col).det

theorem minorDichotomy (A B : Matrix ι ι ℚ_[p]) (row col : κ → ι)
    (e : ℕ → ι → ℤ) (r b : ι → ℚ) (P : ℕ → Prop)
    (N : ℕ) (hN : P N)
    (law : ∀ n, P n → ∀ i, (e n i : ℚ) = r i * 2^n + b i) :
    (∀ n, P n → scaledMinor A B row col e n = 0) ∨
    ∃ (s c : ℚ), ∀ᶠ n in atTop, P n →
      scaledMinor A B row col e n ≠ 0 ∧
      ((scaledMinor A B row col e n).valuation : ℚ) = s*2^n+c := by
  let a := fun f : κ → ι => (∏ i, A (row i) (f i)) * (B.submatrix f col).det
  let E := fun n (f : κ → ι) => ∑ i, e n (f i)
  let R := fun f : κ → ι => ∑ i, r (f i)
  let C := fun f : κ → ι => ∑ i, b (f i)
  have sumLaw (n : ℕ) (hn : P n) (f : κ → ι) (_ : f ∈ Finset.univ) :
      (E n f : ℚ) = R f * 2^n + C f := by
    simp only [E,R,C,Int.cast_sum,law n hn,Finset.sum_add_distrib,Finset.sum_mul]
  have expand (n : ℕ) : scaledMinor A B row col e n =
      ∑ f : κ → ι, a f * (p : ℚ_[p]) ^ E n f := by
    unfold scaledMinor
    rw [diagonalExpansion]
    apply Finset.sum_congr rfl
    intro f _
    have pn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have prod (t : Finset κ) : (∏ i ∈ t, (p : ℚ_[p]) ^ e n (f i)) =
        (p : ℚ_[p]) ^ (∑ i ∈ t, e n (f i)) := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ pn]
    exact congrArg (fun z => a f * z) (prod Finset.univ)
  rcases phaseSum Finset.univ a E R C P N hN sumLaw with hz | ⟨s,_,c,h⟩
  · exact Or.inl fun n hn => (expand n).trans (hz n hn)
  · refine Or.inr ⟨s,c,?_⟩
    filter_upwards [h] with n hn hpn
    rw [expand]
    exact hn hpn

end Q473Plus.Exact

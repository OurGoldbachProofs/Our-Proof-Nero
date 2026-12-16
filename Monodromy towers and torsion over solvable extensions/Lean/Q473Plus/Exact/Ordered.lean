import Q473Plus.Exact.MatrixSpectrum

namespace Q473Plus.Exact
open Matrix Filter
variable {k m : ℕ}

def firstIndices (h : k ≤ m) : Fin k ↪ Fin m :=
  ⟨Fin.castLE h,fun _ _ e => Fin.ext (congrArg (fun x : Fin m => x.val) e)⟩

theorem firstLeast (r : Fin m → ℚ) (hr : Monotone r) (h : k ≤ m) (g : Fin k ↪ Fin m) :
    (∑ i, r (firstIndices h i)) ≤ ∑ i, r (g i) := by
  classical
  let σ := Tuple.sort g
  have strict : StrictMono (g ∘ σ) :=
    (Tuple.monotone_sort g).strictMono_of_injective (g.injective.comp σ.injective)
  have lower (j : ℕ) (hj : j < k) : j ≤ ((g ∘ σ) ⟨j,hj⟩).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      have hj' : j < k := by omega
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hj')
        (strict (show (⟨j,hj'⟩ : Fin k) < ⟨j+1,hj⟩ from Nat.lt_succ_self j)))
  rw [← Equiv.sum_comp σ (fun i => r (g i))]
  exact Finset.sum_le_sum fun i _ => hr (show firstIndices h i ≤ g (σ i) from lower i i.isLt)

variable {p : ℕ} [Fact p.Prime]

theorem minimumUnique {I : Type*} {f : I → ℚ_[p]} {x y : ℚ}
    (hx : realizesMinimum f x) (hy : realizesMinimum f y) : x = y := by
  obtain ⟨i,hi,he⟩ := hx.1
  obtain ⟨j,hj,hf⟩ := hy.1
  exact le_antisymm ((hx.2 j hj).trans_eq hf) ((hy.2 i hi).trans_eq he)

theorem orderedInvariantFactors {S : Type*} [Finite S]
    (A B U V : S → Matrix (Fin m) (Fin m) ℚ_[p])
    (ua : ∀ s, U s * A s = 1) (bv : ∀ s, B s * V s = 1)
    (phase : ℕ → S) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, phase (n+q) = phase n)
    (e : ℕ → Fin m → ℤ) (r : Fin m → ℚ) (b : S → Fin m → ℚ)
    (hr : Monotone r)
    (law : ∀ᶠ n in atTop, ∀ i, (e n i : ℚ) = r i * 2^n + b (phase n) i)
    (d : ℕ → ℕ → ℚ)
    (minima : ∀ k ≤ m, ∀ᶠ n in atTop,
      minorMinimum (Fin k) (A (phase n) * diagonal (fun i => (p : ℚ_[p]) ^ e n i) *
        B (phase n)) (d k n)) (j : Fin m) :
    ∃ c : ℕ → ℚ, Function.Periodic c q ∧ ∀ᶠ n in atTop,
      d (j.val+1) n - d j.val n = r j * 2^n + c n := by
  have partialLaw (k : ℕ) (hk : k ≤ m) :
      ∃ c : ℕ → ℚ, Function.Periodic c q ∧ ∀ᶠ n in atTop,
        d k n = (∑ i, r (firstIndices hk i)) * 2^n + c n := by
    obtain ⟨c,hc,he⟩ := matrixSpectrum A B U V ua bv phase hq cycle e r b law
      (firstIndices hk) (firstLeast r hr hk)
    refine ⟨c,hc,?_⟩
    filter_upwards [minima k hk,he] with n h h'
    exact minimumUnique h h'
  obtain ⟨a,ha,h₁⟩ := partialLaw (j.val+1) j.isLt
  obtain ⟨c,hc,h₀⟩ := partialLaw j.val j.isLt.le
  refine ⟨fun n => a n - c n,fun n => congrArg₂ (· - ·) (ha n) (hc n),?_⟩
  filter_upwards [h₁,h₀] with n h₁' h₀'
  rw [h₁',h₀',Fin.sum_univ_castSucc]
  change ((∑ i, r (firstIndices j.isLt.le i)) + r j)*2^n+a n -
    ((∑ i, r (firstIndices j.isLt.le i))*2^n+c n) = _
  ring

end Q473Plus.Exact

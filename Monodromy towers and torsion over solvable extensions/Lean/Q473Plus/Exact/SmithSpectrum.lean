import Q473Plus.Exact.Smith

namespace Q473Plus.Exact
open Matrix Filter
variable {p m : ℕ} [Fact p.Prime]

def smithPresentation (D : Matrix (Fin m) (Fin m) ℚ_[p]) (a : Fin m → ℤ) : Prop :=
  Monotone a ∧ ∃ A B U V : Matrix (Fin m) (Fin m) ℚ_[p],
    U*A = 1 ∧ B*V = 1 ∧ (∀ i j, ‖A i j‖ ≤ 1) ∧ (∀ i j, ‖B i j‖ ≤ 1) ∧
    (∀ i j, ‖U i j‖ ≤ 1) ∧ (∀ i j, ‖V i j‖ ≤ 1) ∧
    D = A * diagonal (fun i => (p : ℚ_[p]) ^ a i) * B

theorem smithSpectrum {S : Type*} [Finite S]
    (A B U V : S → Matrix (Fin m) (Fin m) ℚ_[p])
    (ua : ∀ s, U s * A s = 1) (bv : ∀ s, B s * V s = 1)
    (phase : ℕ → S) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, phase (n+q) = phase n)
    (e a : ℕ → Fin m → ℤ) (r : Fin m → ℚ) (b : S → Fin m → ℚ)
    (hr : Monotone r)
    (law : ∀ᶠ n in atTop, ∀ i, (e n i : ℚ) = r i * 2^n + b (phase n) i)
    (smith : ∀ᶠ n in atTop, smithPresentation
      (A (phase n) * diagonal (fun i => (p : ℚ_[p]) ^ e n i) * B (phase n)) (a n))
    (j : Fin m) :
    ∃ c : ℕ → ℚ, Function.Periodic c q ∧ ∀ᶠ n in atTop,
      (a n j : ℚ) = r j * 2^n + c n := by
  let d := fun k n => if h : k ≤ m then (∑ i, (a n (firstIndices h i) : ℚ)) else 0
  have minima (k : ℕ) (hk : k ≤ m) : ∀ᶠ n in atTop,
      minorMinimum (Fin k) (A (phase n) * diagonal (fun i => (p : ℚ_[p]) ^ e n i) *
        B (phase n)) (d k n) := by
    filter_upwards [smith] with n hn
    obtain ⟨hs,F,G,X,Y,hx,hy,hf,hg,hu,hv,eq⟩ := hn
    unfold d
    rw [eq,dite_eq_left hk]
    exact smithMinimum k hk F G X Y hx hy hf hg hu hv (a n) hs
  obtain ⟨c,hc,h⟩ := orderedInvariantFactors A B U V ua bv phase hq cycle e r b hr law
    d minima j
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  unfold d at hn
  rw [dite_eq_left (show j.val+1 ≤ m from j.isLt),dite_eq_left j.isLt.le,
    Fin.sum_univ_castSucc] at hn
  change ((∑ i, (a n (firstIndices j.isLt.le i) : ℚ)) + (a n j : ℚ)) -
    (∑ i, (a n (firstIndices j.isLt.le i) : ℚ)) = _ at hn
  simpa only [add_sub_cancel_left] using hn

end Q473Plus.Exact

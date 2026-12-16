import Mathlib

namespace Q484.FourierCut

noncomputable section

variable {U E : Type*} [AddCommGroup E] [Module ℝ E] {d J : ℕ}

/-- The head of the word is the outermost directional derivative. -/
def wordDeriv (v : Fin d → E) : List (Fin d) → (E → ℂ) → E → ℂ
  | [], f, x => f x
  | i :: l, f, x => deriv (fun t : ℝ => wordDeriv v l f (x + t • v i)) 0

def multiDeriv (v : Fin d → E) (a : Fin d → ℕ) (f : E → ℂ) : E → ℂ :=
  wordDeriv v ((List.ofFn fun i : Fin d => List.replicate (a i) i).flatten) f

open Filter Topology

section Local

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

theorem wordDeriv_congr (v : Fin d → E) (l : List (Fin d)) {f g : E → ℂ} {x : E}
    (h : f =ᶠ[𝓝 x] g) : wordDeriv v l f x = wordDeriv v l g x := by
  induction l generalizing x with
  | nil => exact h.eq_of_nhds
  | cons i l ih =>
    simp only [wordDeriv]
    apply Filter.EventuallyEq.deriv_eq
    have ht : Tendsto (fun t : ℝ => x + t • v i) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => x + t • v i) := by fun_prop
      simpa using hc.tendsto (0 : ℝ)
    filter_upwards [ht.eventually (eventually_eventually_nhds.mpr h)] with t ht'
    exact ih ht'

theorem multiDeriv_congr (v : Fin d → E) (a : Fin d → ℕ) {f g : E → ℂ} {x : E}
    (h : f =ᶠ[𝓝 x] g) : multiDeriv v a f x = multiDeriv v a g x :=
  wordDeriv_congr v _ h

end Local

private theorem word_exponents (l : List (Fin d)) :
    ∃ a : Fin d → ℕ, (∑ i, a i) = l.length ∧
      ∀ z : Fin d → ℂ, (l.map z).prod = ∏ i, z i ^ a i := by
  induction l with
  | nil => exact ⟨fun _ => 0, by simp, by simp⟩
  | cons i l ih =>
    obtain ⟨a, ha, hz⟩ := ih
    refine ⟨fun j => a j + if j = i then 1 else 0, ?_, ?_⟩
    · simp [Finset.sum_add_distrib, ha]
    · intro z
      simp only [List.map_cons, List.prod_cons, hz, pow_add, Finset.prod_mul_distrib]
      have hpow (j : Fin d) :
          z j ^ (if j = i then 1 else 0 : ℕ) = if j = i then z j else 1 := by
        split <;> simp
      simp [hpow, mul_comm]

theorem hasSum_wordDeriv (v : Fin d → E) (g : U → E → ℂ) (z : U → Fin d → ℂ)
    (f : E → ℂ) (hf : ∀ x, HasSum (fun u => g u x) (f x))
    (hg : ∀ u x i t, HasDerivAt (fun s : ℝ => g u (x + s • v i))
      (g u (x + t • v i) * z u i) t)
    (hb : ∀ a : Fin d → ℕ, (∑ i, a i) ≤ J →
      ∃ b : U → ℝ, Summable b ∧ ∀ u x, ‖g u x * ∏ i, z u i ^ a i‖ ≤ b u)
    (l : List (Fin d)) (hl : l.length ≤ J) (x : E) :
    HasSum (fun u => g u x * (l.map (z u)).prod) (wordDeriv v l f x) := by
  induction l generalizing x with
  | nil => simpa [wordDeriv] using hf x
  | cons i l ih =>
    have hs := ih (Nat.le_trans (Nat.le_succ l.length) hl)
    obtain ⟨a, ha, hz⟩ := word_exponents (i :: l)
    obtain ⟨b, hsum, hbound⟩ := hb a (ha.le.trans hl)
    have hmajor (u : U) (y : E) : ‖g u y * ((i :: l).map (z u)).prod‖ ≤ b u := by
      rw [hz]
      exact hbound u y
    have hd := hasDerivAt_tsum
      (g := fun u (t : ℝ) => g u (x + t • v i) * (l.map (z u)).prod)
      (g' := fun u (t : ℝ) => g u (x + t • v i) * ((i :: l).map (z u)).prod)
      (y₀ := (0 : ℝ)) hsum
      (fun u t => by
        simpa only [List.map_cons, List.prod_cons, mul_assoc] using
          (hg u x i t).mul_const (l.map (z u)).prod)
      (fun u t => hmajor u (x + t • v i))
      (hs (x + (0 : ℝ) • v i)).summable (0 : ℝ)
    have he : (fun t : ℝ => ∑' u, g u (x + t • v i) * (l.map (z u)).prod) =
        (fun t : ℝ => wordDeriv v l f (x + t • v i)) :=
      funext fun t => (hs _).tsum_eq
    rw [he] at hd
    have h : Summable (fun u => g u x * ((i :: l).map (z u)).prod) :=
      hsum.of_norm_bounded (fun u => hmajor u x)
    rw [wordDeriv, hd.deriv, zero_smul, add_zero]
    exact h.hasSum

theorem hasSum_multiDeriv (v : Fin d → E) (g : U → E → ℂ) (z : U → Fin d → ℂ)
    (f : E → ℂ) (hf : ∀ x, HasSum (fun u => g u x) (f x))
    (hg : ∀ u x i t, HasDerivAt (fun s : ℝ => g u (x + s • v i))
      (g u (x + t • v i) * z u i) t)
    (hb : ∀ a : Fin d → ℕ, (∑ i, a i) ≤ J →
      ∃ b : U → ℝ, Summable b ∧ ∀ u x, ‖g u x * ∏ i, z u i ^ a i‖ ≤ b u)
    (a : Fin d → ℕ) (ha : (∑ i, a i) ≤ J) (x : E) :
    HasSum (fun u => g u x * ∏ i, z u i ^ a i) (multiDeriv v a f x) := by
  have hl : (List.ofFn fun i : Fin d => List.replicate (a i) i).flatten.length ≤ J := by
    simpa [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn] using ha
  simpa [multiDeriv, List.map_flatten, List.prod_flatten, List.map_ofFn,
    Function.comp_def, List.prod_ofFn] using hasSum_wordDeriv v g z f hf hg hb _ hl x

end
end Q484.FourierCut

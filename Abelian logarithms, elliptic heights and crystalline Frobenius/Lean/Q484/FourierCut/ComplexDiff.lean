import Mathlib

namespace Q484.FourierCut

noncomputable section

open Filter Topology

variable {U : Type*} {d J : ℕ}

def complexSymbol (v : Fin d → Fin d → ℂ) (a : U → Fin d → ℂ) (u : U) (i : Fin d) : ℂ :=
  ∑ j, v i j * a u j

/-- Complex linear combinations of real coordinate derivatives. -/
def complexWordDeriv (v : Fin d → Fin d → ℂ) :
    List (Fin d) → ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℂ
  | [], f, x => f x
  | i :: l, f, x => ∑ j, v i j *
      deriv (fun t : ℝ => complexWordDeriv v l f (x + t • Pi.single j 1)) 0

def complexMultiDeriv (v : Fin d → Fin d → ℂ) (k : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℂ) : (Fin d → ℝ) → ℂ :=
  complexWordDeriv v ((List.ofFn fun i : Fin d => List.replicate (k i) i).flatten) f

theorem complexWordDeriv_congr (v : Fin d → Fin d → ℂ) (l : List (Fin d))
    {f g : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} (h : f =ᶠ[𝓝 x] g) :
    complexWordDeriv v l f x = complexWordDeriv v l g x := by
  induction l generalizing x with
  | nil => exact h.eq_of_nhds
  | cons i l ih =>
    simp only [complexWordDeriv]
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (v i j * ·)
    apply Filter.EventuallyEq.deriv_eq
    have ht : Tendsto (fun t : ℝ => x + t • Pi.single j 1) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => x + t • Pi.single j 1) := by fun_prop
      simpa using hc.tendsto (0 : ℝ)
    filter_upwards [ht.eventually h.eventuallyEq_nhds] with t ht'
    exact ih ht'

theorem complexMultiDeriv_congr (v : Fin d → Fin d → ℂ) (k : Fin d → ℕ)
    {f g : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} (h : f =ᶠ[𝓝 x] g) :
    complexMultiDeriv v k f x = complexMultiDeriv v k g x :=
  complexWordDeriv_congr v _ h

variable (v : Fin d → Fin d → ℂ) (g : U → (Fin d → ℝ) → ℂ) (a : U → Fin d → ℂ)
    (f : (Fin d → ℝ) → ℂ) (hf : ∀ x, HasSum (fun u => g u x) (f x))
    (hg : ∀ u x j t, HasDerivAt (fun s : ℝ => g u (x + s • Pi.single j 1))
      (g u (x + t • Pi.single j 1) * a u j) t)
    (hb : ∀ l : List (Fin d), l.length ≤ J →
      ∃ b : U → ℝ, Summable b ∧ ∀ u x, ‖g u x * (l.map (complexSymbol v a u)).prod‖ ≤ b u)
    (hc : ∀ l : List (Fin d), l.length < J → ∀ j,
      ∃ b : U → ℝ, Summable b ∧ ∀ u x,
        ‖g u x * (l.map (complexSymbol v a u)).prod * a u j‖ ≤ b u)

include hf hg hb hc

theorem hasSum_complexWordDeriv (l : List (Fin d)) (hl : l.length ≤ J) (x : Fin d → ℝ) :
    HasSum (fun u => g u x * (l.map (complexSymbol v a u)).prod)
      (complexWordDeriv v l f x) := by
  induction l generalizing x with
  | nil => simpa [complexWordDeriv] using hf x
  | cons i l ih =>
    have hs := ih (Nat.le_trans (Nat.le_succ l.length) hl)
    obtain ⟨b, hsum, hbound⟩ := hb l (Nat.le_trans (Nat.le_succ l.length) hl)
    have hj (j : Fin d) :
        HasSum (fun u => g u x * (l.map (complexSymbol v a u)).prod * a u j)
          (deriv (fun t : ℝ => complexWordDeriv v l f (x + t • Pi.single j 1)) 0) := by
      obtain ⟨c, hcSum, hcBound⟩ := hc l hl j
      have hd := hasDerivAt_tsum
        (g := fun u (t : ℝ) => g u (x + t • Pi.single j 1) * (l.map (complexSymbol v a u)).prod)
        (g' := fun u (t : ℝ) => g u (x + t • Pi.single j 1) *
          (l.map (complexSymbol v a u)).prod * a u j)
        (y₀ := (0 : ℝ)) hcSum
        (fun u t => by
          simpa only [mul_right_comm (g u (x + t • Pi.single j 1)) (a u j)] using
            (hg u x j t).mul_const (l.map (complexSymbol v a u)).prod)
        (fun u t => hcBound u (x + t • Pi.single j 1))
        (hsum.of_norm_bounded (fun u => hbound u (x + (0 : ℝ) • Pi.single j 1))) (0 : ℝ)
      have he : (fun t : ℝ => ∑' u, g u (x + t • Pi.single j 1) *
          (l.map (complexSymbol v a u)).prod) =
          (fun t : ℝ => complexWordDeriv v l f (x + t • Pi.single j 1)) :=
        funext fun t => (hs _).tsum_eq
      rw [he] at hd
      rw [hd.deriv, zero_smul, add_zero]
      exact (hcSum.of_norm_bounded (fun u => hcBound u x)).hasSum
    rw [complexWordDeriv]
    have he : (fun u => g u x * ((i :: l).map (complexSymbol v a u)).prod) =
        (fun u => ∑ j, v i j * (g u x * (l.map (complexSymbol v a u)).prod * a u j)) := by
      funext u
      rw [List.map_cons, List.prod_cons, complexSymbol, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    exact hasSum_sum (s := Finset.univ) (fun j _ => (hj j).mul_left (v i j))

theorem hasSum_complexMultiDeriv (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) (x : Fin d → ℝ) :
    HasSum (fun u => g u x * ∏ i, complexSymbol v a u i ^ k i)
      (complexMultiDeriv v k f x) := by
  have hl : (List.ofFn fun i : Fin d => List.replicate (k i) i).flatten.length ≤ J := by
    simpa [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn] using hk
  simpa [complexMultiDeriv, List.map_flatten, List.prod_flatten, List.map_ofFn,
    Function.comp_def, List.prod_ofFn] using hasSum_complexWordDeriv v g a f hf hg hb hc _ hl x

end
end Q484.FourierCut

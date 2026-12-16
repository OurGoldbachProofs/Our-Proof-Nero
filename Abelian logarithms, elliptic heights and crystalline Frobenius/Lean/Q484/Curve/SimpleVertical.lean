import Q484.Curve.AugmentedTangent
import Q484.Curve.VerticalIsogeny

namespace Q484.Curve
open Module MvPolynomial

/-- For a geometrically simple target the connected vertical kernel
is zero or the whole target. In the second case the augmented minor
test puts every coordinate vector into the original logarithm span. -/
theorem simple_vertical_graph_kernel
    {k K σ τ ρ J B W : Type*} [Field k] [Infinite k] [Field K] [Algebra k K]
    [Fintype ρ] [Fintype J] [AddCommGroup B] [Module ℚ B] [AddCommGroup W] [Module ℚ W]
    (M : Matrix ρ J (MvPolynomial σ k)) {x : σ → K} (hx : AlgebraicIndependent k x)
    (proper : columnsAt M x ≠ ⊤)
    (N : Matrix ρ (Option J) (MvPolynomial τ k)) {u : τ → K}
    (hu : AlgebraicIndependent k u)
    (original : ∀ i j, aeval u (N i (some j)) = aeval x (M i j))
    (added : (fun i => aeval u (N i none)) ∈ columnsAt M x)
    (T : Submodule k ((σ → k) × (ρ → k))) (U : Submodule k (ρ → k))
    (onto : ∀ y, ∃ z, (y, z) ∈ T)
    (vertical : ∀ w ∈ U, ((0 : σ → k), w) ∈ T)
    (param : ∀ y z, (y,z) ∈ T → ∃ v : τ → k,
      (∀ i j, aeval v (N i (some j)) = aeval y (M i j)) ∧
      ∀ i, aeval v (N i none) = z i)
    (simple : U = ⊥ ∨ U = ⊤) (G : Submodule ℚ (B × W))
    (finite : U = ⊥ → ∀ w : W, ((0 : B),w) ∈ G → ∃ n : ℕ, 0 < n ∧ n • w = 0) :
    ∀ w : W, ((0 : B),w) ∈ G → w = 0 := by
  classical
  have bot : U = ⊥ := by
    rcases simple with h | h
    · exact h
    have incl := vertical_of_augmented_parameters M hx N hu original added T U onto vertical param
    exfalso
    apply proper
    apply top_unique
    intro z _
    have sum : ∑ i : ρ, z i • Pi.single i (1 : K) = z := by
      funext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · simp
    rw [← sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have hi := incl (Pi.single i (1 : k)) (by rw [h]; trivial)
    have he : (fun j => algebraMap k K ((Pi.single i (1 : k) : ρ → k) j)) = Pi.single i (1 : K) := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hji]
    rwa [he] at hi
  intro w hw
  obtain ⟨n,hn,hz⟩ := finite bot w hw
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hz
  exact (smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

end Q484.Curve


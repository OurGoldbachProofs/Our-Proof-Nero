import Q484.Tensor.WordMap
import Q484.Tensor.PolynomialPath

namespace Q484.Tensor
open MvPolynomial

theorem weightedWords_degree {I J W U F V : Type*} [Fintype I] [DecidableEq I] [Field F]
    (s : Finset W) (w : W → F) (c : Matrix I J F) (letters : W → List U)
    (L : U → Matrix I I (MvPolynomial V F)) (D : W → Matrix I J (MvPolynomial V F))
    (n d : ℕ) (hl : ∀ k ∈ s, (letters k).length ≤ n)
    (hL : ∀ u i j, (L u i j).totalDegree ≤ d)
    (hD : ∀ k ∈ s, ∀ i j, (D k i j).totalDegree ≤ d) (i : I) (j : J) :
    ((weightedWords s (fun k => C (w k)) (c.map C) letters L D) i j).totalDegree ≤
      (n + 1) * d := by
  simp only [weightedWords, Matrix.of_apply, Matrix.map_apply]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum s _).trans (Finset.sup_le fun k hk => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (polynomialPathDegree ((letters k).map L) (D k) d ?_ (hD k hk) i j).trans ?_
  · intro A hA
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hA
    exact hL u
  · rw [List.length_map]
    exact Nat.mul_le_mul_right d (Nat.succ_le_succ (hl k hk))

theorem weightedWords_map_degree {I J W U F V K : Type*} [Fintype I] [DecidableEq I]
    [Field F] [Field K] (σ : F →+* K)
    (s : Finset W) (w : W → F) (c : Matrix I J F) (letters : W → List U)
    (L : U → Matrix I I (MvPolynomial V F)) (D : W → Matrix I J (MvPolynomial V F))
    (n d : ℕ) (hl : ∀ k ∈ s, (letters k).length ≤ n)
    (hL : ∀ u i j, (MvPolynomial.map σ (L u i j)).totalDegree ≤ d)
    (hD : ∀ k ∈ s, ∀ i j, (MvPolynomial.map σ (D k i j)).totalDegree ≤ d) (i : I) (j : J) :
    (((weightedWords s (fun k => C (w k)) (c.map C) letters L D).map
      (MvPolynomial.map σ)) i j).totalDegree ≤ (n + 1) * d := by
  rw [weightedWords_map]
  have h := weightedWords_degree s (fun k => σ (w k)) (c.map σ) letters
    (fun u => (L u).map (MvPolynomial.map σ)) (fun k => (D k).map (MvPolynomial.map σ))
    n d hl hL hD i j
  simpa only [weightedWords, Matrix.of_apply, Matrix.map_apply, MvPolynomial.map_C] using h

end Q484.Tensor

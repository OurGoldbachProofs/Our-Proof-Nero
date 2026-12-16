import Q484.HeightGrid.DiscSelection
import Q484.HeightGrid.NodesNorm

namespace Q484.HeightGrid
open NumberField Module Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
open scoped NumberField
variable {F S : Type} [Field F] [NumberField F]

def clearsGrid (n : ℕ) (p : MvPolynomial S F) : Prop :=
  ∃ b : MvPolynomial S (𝓞 F), C (n : F) * p = MvPolynomial.map (algebraMap (𝓞 F) F) b

theorem clearsGrid.eval_node {n L : ℕ} {p : MvPolynomial S F} (h : clearsGrid n p)
    (u : S → Fin L) :
    ∃ y : 𝓞 F, (n : F) * eval (fun i => gridNode F (u i)) p = algebraMap (𝓞 F) F y := by
  obtain ⟨b, hb⟩ := h
  let x : S → 𝓞 F := fun i => ((u i).val : 𝓞 F)
  let z := fun i => gridNode F (u i)
  have he : (eval z).comp (MvPolynomial.map (algebraMap (𝓞 F) F)) =
      (algebraMap (𝓞 F) F).comp (eval x) := by
    ext <;> simp [x, z, gridNode]
  refine ⟨eval x b, ?_⟩
  have ht := DFunLike.congr_fun he b
  simp only [RingHom.comp_apply, ← hb, map_mul, eval_C] at ht
  exact ht

variable {U V I J : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 1200000 in
theorem marked_disc_cost (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (q t d : ℕ)
    (htpos : 0 < t) (poly : U → V → Word I J r → MvPolynomial (MarkParam I J) F)
    (node : MarkParam I J → Fin (t*d+1)) (n b : ℕ) (hn : 0 < n) (hb : 0 < b)
    (hp : ∀ u v w, clearsGrid n (poly u v w))
    (hc : ∀ w, clearsGrid b (coefficients row col r f a F w))
    (cost : ℝ)
    (budget : Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * Real.logb 2 ((n*b : ℕ) : ℝ) ≤ cost) :
    ∀ ht : ∃ j, markedPaths row col r f a t d poly node j ≠ 0,
      discCost (shiftFraction q (markedPaths row col r f a t d poly node) ht) ≤ cost := by
  intro ht
  let T := fun j : U × V => eval (fun i => gridNode F (node i))
    (contract row col r f a (poly j.1 j.2))
  by_cases hT : ∃ j, T j ≠ 0
  · refine (power_discCost q t T (markedPaths row col r f a t d poly node)
      (fun j i => (j.1 i, j.2 i)) (fun _ => rfl) hT ht).trans ?_
    have hclear : ((n*b : ℕ) : F) ∈ shiftIdeal 0 T := by
      rw [mem_shiftIdeal]
      intro j
      choose y hy using fun w => (hp j.1 j.2 w).eval_node node
      choose z hz using fun w => (hc w).eval_node node
      refine ⟨∑ w, y w * z w, ?_⟩
      simp only [T, contract, map_sum, map_mul, pow_zero, one_mul, Finset.mul_sum, Nat.cast_mul]
      apply Finset.sum_congr rfl
      intro w _
      rw [← hy w, ← hz w]
      ac_rfl
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (node_norm_bound T hT (n*b) (Nat.mul_pos hn hb) hclear) (Nat.cast_nonneg t))).trans budget
  · push Not at hT
    obtain ⟨j, hj⟩ := ht
    exfalso
    apply hj
    unfold markedPaths
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, htpos⟩ : Fin t))
      (hT (j.1 ⟨0, htpos⟩, j.2 ⟨0, htpos⟩))

end Q484.HeightGrid


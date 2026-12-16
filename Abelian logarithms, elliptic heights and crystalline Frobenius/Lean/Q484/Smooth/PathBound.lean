import Q484.Tensor.Path
import Q484.Smooth.Ideal

namespace Q484.Smooth

open Q484.Tensor

variable {I J K : Type*} [Fintype I] [DecidableEq I] [NormedField K]

/-- Every factor used in the actual path expansion inherits an entry bound
from a station or the endpoint. -/
theorem pathFactor_property {F : Type*} [CommSemiring F] (D : Matrix I J F) (j : J) (L : List (Matrix I I F))
    (i : I) (p : Fin L.length → I) (t : Fin (L.length + 1)) (P : F → Prop)
    (hd : ∀ a, P (D a j))
    (hl : ∀ A ∈ L, ∀ a b, P (A a b)) :
    P (pathFactor D j L i p t) := by
  induction L generalizing i with
  | nil => exact hd i
  | cons A L ih =>
    change Fin (L.length + 1 + 1) at t
    refine Fin.cases ?_ (fun r => ?_) t
    · simpa only [pathFactor, Fin.cases_zero] using hl A (List.mem_cons_self ..) i (p 0)
    · simpa only [pathFactor, Fin.cases_succ] using
        ih (p 0) (fun k => p k.succ) r (fun M h => hl M (List.mem_cons_of_mem _ h))

/-- Lines 812–818. The number of free intermediate indices is precisely
the length of the list. The endpoint contributes one more factor. -/
theorem pathEntry_bound {F : Type*} [NormedField F] (D : Matrix I J F) (j : J) (L : List (Matrix I I F))
    (i : I) (B : ℝ) (hd : ∀ a, ‖D a j‖ ≤ B)
    (hl : ∀ A ∈ L, ∀ a b, ‖A a b‖ ≤ B) :
    ‖(L.prod * D) i j‖ ≤
      (Fintype.card I : ℝ) ^ L.length * B ^ (L.length + 1) := by
  classical
  rw [pathExpansion]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p : Fin L.length → I, B ^ (L.length + 1) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_prod]
      simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
        (f := fun t => ‖pathFactor D j L i p t‖) (g := fun _ => B)
        (fun t _ => norm_nonneg _) (fun t _ => pathFactor_property D j L i p t (fun x => ‖x‖ ≤ B) hd hl))
    _ = _ := by simp

/-- A station is a sum of words. This bound includes the summation
over word choices without enumerating the product of the station lists. -/
theorem stationEntry_bound {W : Type*} (words : Finset W)
    (A : W → Matrix I I K) (B : ℝ)
    (h : ∀ w ∈ words, ∀ i j, ‖A w i j‖ ≤ B) (i j : I) :
    ‖(∑ w ∈ words, A w) i j‖ ≤ (words.card : ℝ) * B := by
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := words) (f := fun w => ‖A w i j‖)
    (g := fun _ => B) (fun w hw => h w hw i j)

theorem pathEntry_clear {R F α : Type*} [CommRing R] [CommRing F] [Algebra R F]
    (den : α → Ideal R) (s : Finset α)
    (D : Matrix I J F) (j : J) (L : List (Matrix I I F)) (i : I)
    (n : ℕ) (hn : L.length + 1 ≤ n)
    (hd : ∀ a, ∃ r ∈ s, IdealClears (den r) (D a j))
    (hl : ∀ A ∈ L, ∀ a b, ∃ r ∈ s, IdealClears (den r) (A a b)) :
    IdealClears ((∏ r ∈ s, den r) ^ n) ((L.prod * D) i j) := by
  classical
  rw [pathExpansion]
  exact idealClearsPaths den s Finset.univ (fun _ : Fin L.length → I => L.length + 1)
    (pathFactor D j L i) n (fun _ _ => hn) (fun p _ t =>
      pathFactor_property D j L i p t (fun x => ∃ r ∈ s, IdealClears (den r) x) hd hl)

end Q484.Smooth



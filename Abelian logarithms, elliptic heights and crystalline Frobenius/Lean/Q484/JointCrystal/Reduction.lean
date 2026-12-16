import Q484.JointCrystal.ManyTests

namespace Q484.JointCrystal
open Q484.Crystal
variable {ι κ J : Type} {k : ℕ}

set_option maxHeartbeats 1600000 in
private theorem universalEntry (b : Fin 5 → ℤ) (i j : Col ι κ) :
    ∃ n : ℤ, ∀ (K : Type) [Field K], (n : K) =
      shearColMatrix (fun r => (b r : K)) i j := by
  classical
  have h (u v : Fin 2) : ∃ n : ℤ, ∀ (K : Type) [Field K],
      (n : K) = fiveShears (fun r => (b r : K)) u v := by
    let U (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, t; 0, 1]
    let L (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; t, 1]
    refine ⟨(U (b 0) * L (b 1) * U (b 2) * L (b 3) * U (b 4)) u v, ?_⟩
    intro K _
    fin_cases u <;> fin_cases v <;>
      simp [U, L, fiveShears, upperShear, lowerShear, Matrix.mul_apply, Fin.sum_univ_two]
  cases i <;> cases j <;>
    simp only [shearColMatrix, pureColMatrix, Matrix.of_apply] <;>
    split <;> first | exact h _ _ | exact ⟨0, fun _ _ => Int.cast_zero⟩ |
      exact ⟨1, fun _ _ => Int.cast_one⟩

theorem shearTensorInt_field (K : Type) [Field K] (b : Fin 5 → ℤ)
    (i j : Fin k → Col ι κ) : (shearTensorInt b i j : K) =
      ∏ t, shearColMatrix (fun r => (b r : K)) (i t) (j t) := by
  choose n hn using fun t => universalEntry b (i t) (j t)
  have he : shearTensorInt b i j = ∏ t, n t := by
    apply Int.cast_injective (α := ℂ)
    rw [shearTensorInt_cast, Int.cast_prod]
    exact Finset.prod_congr rfl fun t _ => (hn t ℂ).symm
  rw [he, Int.cast_prod]
  exact Finset.prod_congr rfl fun t _ => hn t K

variable [Fintype (Col ι κ)]

noncomputable def modTensor (p : ℕ) (g : Matrix (Col ι κ) (Col ι κ) (ZMod p))
    (x : (Fin k → Col ι κ) → ZMod p) (i : Fin k → Col ι κ) : ZMod p :=
  ∑ l : Fin k → Col ι κ, (∏ t, g (i t) (l t)) * x l

theorem stable_of_reduction (p : ℕ) (hp : Nat.Prime p) (b : Fin 5 → ℤ)
    (v : J → (Fin k → Col ι κ) → ℤ)
    (W U : Submodule (ZMod p) ((Fin k → Col ι κ) → ZMod p))
    (g : Matrix (Col ι κ) (Col ι κ) (ZMod p))
    (reduce : W ⊓ U = Submodule.span (ZMod p) (Set.range (fun j i => (v j i : ZMod p))))
    (stable : ∀ x ∈ W, modTensor p g x ∈ W)
    (pure : letI : Fact p.Prime := ⟨hp⟩
            ∀ x ∈ U, modTensor p (shearColMatrix (fun r => (b r : ZMod p))) x ∈ U)
    (agree : letI : Fact p.Prime := ⟨hp⟩
             ∀ x ∈ U, modTensor p g x =
               modTensor p (shearColMatrix (fun r => (b r : ZMod p))) x) :
    ∀ j, ∃ c : J →₀ ZMod p, ∀ i,
      (∑ l, (shearTensorInt b i l : ZMod p) * (v j l : ZMod p)) =
        ∑ t ∈ c.support, c t * (v t i : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  intro j
  have hj : (fun i => (v j i : ZMod p)) ∈ W ⊓ U := by
    rw [reduce]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hm : modTensor p g (fun i => (v j i : ZMod p)) ∈ W ⊓ U :=
    ⟨stable _ hj.1, by rw [agree _ hj.2]; exact pure _ hj.2⟩
  rw [agree _ hj.2, reduce, ← Finsupp.range_linearCombination] at hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun i => ?_⟩
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, modTensor, shearTensorInt_field] using congrFun hc.symm i

end Q484.JointCrystal

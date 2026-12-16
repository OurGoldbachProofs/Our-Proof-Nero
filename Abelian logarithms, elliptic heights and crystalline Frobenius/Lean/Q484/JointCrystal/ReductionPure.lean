import Q484.JointCrystal.Reduction
import Q484.JointCrystal.Coordinates

namespace Q484.JointCrystal
open Q484.Crystal
variable {ι κ J : Type} {k : ℕ} [Fintype (Col ι κ)]

private theorem shear_cross_zero {K : Type} [Field K] (z : Fin 5 → K)
    (i j : Col ι κ) (hi : ¬pureColumn i) (hj : pureColumn j) :
    shearColMatrix z i j = 0 := by
  classical
  cases i <;> cases j <;> simp_all [pureColumn, shearColMatrix, pureColMatrix]

theorem modTensor_pure (p : ℕ) [Fact p.Prime] (z : Fin 5 → ZMod p)
    (x : (Fin k → Col ι κ) → ZMod p) (hx : x ∈ pureSpace (ZMod p) ι κ k) :
    modTensor p (shearColMatrix z) x ∈ pureSpace (ZMod p) ι κ k := by
  apply (mem_pureSpace _ _).mpr
  intro i hi
  change ¬∀ t, pureColumn (i t) at hi
  obtain ⟨t, ht⟩ := not_forall.mp hi
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : pureWord l
  · apply mul_eq_zero_of_left
    exact Finset.prod_eq_zero (Finset.mem_univ t) (shear_cross_zero z _ _ ht (hl t))
  · rw [(mem_pureSpace _ _).mp hx l hl, mul_zero]

theorem modTensor_agree (p : ℕ) (g h : Matrix (Col ι κ) (Col ι κ) (ZMod p))
    [Fact p.Prime] (agree : ∀ i j, pureColumn j → g i j = h i j)
    (x : (Fin k → Col ι κ) → ZMod p) (hx : x ∈ pureSpace (ZMod p) ι κ k) :
    modTensor p g x = modTensor p h x := by
  funext i
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : pureWord l
  · exact congrArg (· * x l) (Finset.prod_congr rfl fun t _ => agree _ _ (hl t))
  · rw [(mem_pureSpace _ _).mp hx l hl, mul_zero, mul_zero]

theorem stable_of_pure_columns (p : ℕ) [hp : Fact p.Prime] (b : Fin 5 → ℤ)
    (v : J → (Fin k → Col ι κ) → ℤ)
    (W : Submodule (ZMod p) ((Fin k → Col ι κ) → ZMod p))
    (g : Matrix (Col ι κ) (Col ι κ) (ZMod p))
    (reduce : W ⊓ pureSpace (ZMod p) ι κ k =
      Submodule.span (ZMod p) (Set.range (fun j i => (v j i : ZMod p))))
    (stable : ∀ x ∈ W, modTensor p g x ∈ W)
    (agree : ∀ i j, pureColumn j → g i j =
      shearColMatrix (fun r => (b r : ZMod p)) i j) :
    ∀ j, ∃ c : J →₀ ZMod p, ∀ i,
      (∑ l, (shearTensorInt b i l : ZMod p) * (v j l : ZMod p)) =
        ∑ t ∈ c.support, c t * (v t i : ZMod p) :=
  stable_of_reduction p hp.out b v W _ g reduce stable (modTensor_pure p _)
    (modTensor_agree p g _ agree)

end Q484.JointCrystal

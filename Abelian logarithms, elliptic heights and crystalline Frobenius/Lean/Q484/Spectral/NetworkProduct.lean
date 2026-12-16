import Q484.Spectral.DirectSum

namespace Q484.Spectral
noncomputable section
open scoped Classical
variable {S J : Type*} [Fintype S] [Fintype J] {d : J → S → Type*}
  [∀ j i, Fintype (d j i)] {e : S → Type*}

/-- Collect one leg from each factor at every site. -/
def siteProduct (T : ∀ j, ((i : S) → d j i) → ℂ)
    (x : ∀ i, ∀ j, d j i) : ℂ := ∏ j, T j (fun i => x i j)

def factorAssignments (d : J → S → Type*) :
    (∀ j, ∀ i, d j i) ≃ (∀ i, ∀ j, d j i) where
  toFun y i j := y j i
  invFun x j i := x i j
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each matrix can couple several incoming legs at the same site. -/
theorem contract_siteProduct (A : ∀ i, Matrix (e i) (∀ j, d j i) ℂ)
    (T : ∀ j, ((i : S) → d j i) → ℂ) (x : ∀ i, e i) :
    contractSites A (siteProduct T) x =
      ∑ y : ∀ j, ∀ i, d j i,
        (∏ i, A i (x i) (fun j => y j i)) * ∏ j, T j (y j) := by
  unfold contractSites
  rw [← (factorAssignments d).sum_comp]
  rfl

/-- When each local matrix itself factors by leg, contractions commute
with the product even for nonconstant local dimensions. -/
theorem contract_factorwise {b : J → S → Type*}
    (M : ∀ j i, Matrix (b j i) (d j i) ℂ)
    (T : ∀ j, ((i : S) → d j i) → ℂ) :
    contractSites (fun i => Matrix.of (fun (x : ∀ j, b j i) (y : ∀ j, d j i) =>
      ∏ j, M j i (x j) (y j))) (siteProduct T) =
      siteProduct (fun j => contractSites (M j) (T j)) := by
  funext x
  rw [contract_siteProduct]
  simp only [Matrix.of_apply, siteProduct, contractSites]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_comm]

theorem networkProductCost (A : ∀ i, Matrix (e i) (∀ j, d j i) ℂ)
    (T : ∀ j, ((i : S) → d j i) → ℂ)
    (φ : ((∀ i, e i) → ℂ) → ℝ)
    (ψ : ((∀ i, ∀ j, d j i) → ℂ) → ℝ)
    (σ : ∀ j, (((i : S) → d j i) → ℂ) → ℝ)
    (mono : ∀ (M : ∀ i, Matrix (e i) (∀ j, d j i) ℂ) U, φ (contractSites M U) ≤ ψ U)
    (mult : ∀ U, ψ (siteProduct U) = ∏ j, σ j (U j)) :
    φ (contractSites A (siteProduct T)) ≤ ∏ j, σ j (T j) :=
  (mono A _).trans_eq (mult T)

theorem networkProductExp (A : ∀ i, Matrix (e i) (∀ j, d j i) ℂ)
    (T : ∀ j, ((i : S) → d j i) → ℂ)
    (φ : ((∀ i, e i) → ℂ) → ℝ)
    (ψ : ((∀ i, ∀ j, d j i) → ℂ) → ℝ)
    (σ : ∀ j, (((i : S) → d j i) → ℂ) → ℝ)
    (mono : ∀ (M : ∀ i, Matrix (e i) (∀ j, d j i) ℂ) U, φ (contractSites M U) ≤ ψ U)
    (mult : ∀ U, ψ (siteProduct U) = ∏ j, σ j (U j))
    (cost : J → ℝ) (a : ℝ) (hn : ∀ j, 0 ≤ σ j (T j))
    (hc : ∀ j, σ j (T j) ≤ Real.exp (cost j * Real.log 2 / a)) :
    φ (contractSites A (siteProduct T)) ≤ Real.exp ((∑ j, cost j) * Real.log 2 / a) := by
  refine (networkProductCost A T φ ψ σ mono mult).trans ?_
  rw [Finset.sum_mul, Finset.sum_div, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun j _ => hn j) (fun j _ => hc j)

end
end Q484.Spectral

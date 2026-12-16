import Q484.Spectral.TransferMatch
import Q484.Spectral.NetworkProduct

namespace Q484.Spectral
open scoped Classical

variable {ι X Y S : Type} [Fintype ι] [DecidableEq ι] [Fintype S]
  {n : ℕ} {D E : S → Type} [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]

noncomputable def matchingPowerMaps (J : Type) [Fintype J] (D E : S → Type)
    (i : S) : Matrix (J → E i) (J → D i × (E i × D i)) ℂ :=
  Matrix.of fun out z => ∏ k, matchingMaps D E i (out k) (z k)

/-- Group the copies at each site before contraction. Each resulting
coefficient is a product of ordered transfer matrix coefficients. -/
theorem transferPowerMatch {J : Type} [Fintype J]
    (e : (Fin (n+1) → ι) ≃ (∀ i, D i))
    (A : (∀ i, E i) → ℕ → Matrix ι ι ℂ) (R : Matrix ι X ℂ) (L : Matrix Y ι ℂ)
    (x : (∀ i, E i) → X) (y : (∀ i, E i) → Y) (out : ∀ i, J → E i) :
    contractSites (matchingPowerMaps J D E)
      (siteProduct (fun _ : J => transferTensor e A R L x y)) out =
      ∏ k : J, (L * gaugeProduct (A (fun i => out i k)) n * R)
        (y (fun i => out i k)) (x (fun i => out i k)) := by
  have h := contract_factorwise (d := fun _ : J => fun i => D i × (E i × D i))
    (b := fun _ : J => E) (fun _ => matchingMaps D E)
    (fun _ => transferTensor e A R L x y)
  refine (congrFun h out).trans ?_
  exact Finset.prod_congr rfl fun k _ => transferMatch e A R L x y (fun i => out i k)

end Q484.Spectral

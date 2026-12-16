import Q484.Spectral.LatticeProductDef
import Q484.Spectral.SystemIncidence
import Q484.Spectral.SweepUniformSum

namespace Q484.Spectral
noncomputable section
open Real
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {X O S : Type} [Fintype X] [Fintype O] [DecidableEq O] [Fintype S]

theorem placedCellCostProduct (H : OrdinarySystem X) (sites : O → S → X)
    (d : S → Type) [∀ i, Fintype (d i)] (B : O → (∀ s, d s) → ℂ)
    (a : ℝ) (cost : O → ℝ)
    (hn : siteProduct (fun o => incidenceTensor (sites o) d (B o)) ≠ 0)
    (single : ∀ o, B o ≠ 0 → a * (log (H.placed (sites o) d (B o)) / log 2) ≤ cost o) :
    a * (log (H.value (fun x => ∀ o, incidenceBasis (sites o) d x)
      (siteProduct (fun o => incidenceTensor (sites o) d (B o)))) / log 2) ≤ ∑ o, cost o := by
  have hp := zero_lt_one.trans_le (ordinary_one_le _ hn
    (H.value (fun x => ∀ o, incidenceBasis (sites o) d x)) (H.value (fun _ => Unit))
    (H.mono _ _) H.unit)
  rw [H.mult O (fun o => incidenceBasis (sites o) d)
    (fun o => incidenceTensor (sites o) d (B o))] at hp ⊢
  have ht := Finset.prod_ne_zero_iff.mp hp.ne'
  rw [Real.log_prod ht, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun o ho => single o ?_
  intro hz
  apply ht o ho
  rw [hz]
  exact H.zero _

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (E Z G : CellArray c ℝ) (l u : ℝ)
  (p : GridProfile r R l u) (sites : (Fin r → Fin R) → Fin r → X)

def latticeCellCostProduct (H : OrdinarySystem X) (a : ℝ)
    (cost : (Fin r → Fin R) → ℝ) :=
  placedCellCostProduct H sites (latticeBlockAlphabet P)
    (latticeCellBlock c E Z G l u p) a cost

end
end Q484.Spectral

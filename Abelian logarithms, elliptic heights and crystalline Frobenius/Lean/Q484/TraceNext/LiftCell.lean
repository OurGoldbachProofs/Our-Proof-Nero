import Q484.TraceNext.Origin
import Q484.Corners.JetBoxes

namespace Q484.TraceNext
open Q484.Smooth Q484.Corners
noncomputable section

variable {α β G C : Type} {d N k : ℕ} [NeZero N]

def singleFreq {J : ℕ} (q : G → Fin d → ZMod N) (x : JetIndex d J × G)
    (j : Fin d) : ℤ :=
  ((q x.2 j).val : ℤ) + (N : ℤ) * (x.1.val j : ℤ)

variable (qG : α × β → G → Fin d → ZMod N)
    (hqG : ∀ r, Function.Bijective (qG r)) (e : Fin k ≃ α × β × Fin d)
    (J₀ : ℕ)

def jointCell (cell : α × β → JetIndex d J₀ × G → C)
    (p : (α × β → JetIndex d J₀) × (Fin k → Fin N)) (r : α × β) : C :=
  cell r (jetBoxEquiv qG hqG e J₀ p r)

theorem jetFrequency_singleFreq (p : (α × β → JetIndex d J₀) × (Fin k → Fin N))
    (j : α × β × Fin d) :
    jetFrequency e p j = singleFreq (qG (j.1,j.2.1))
      (jetBoxEquiv qG hqG e J₀ p (j.1,j.2.1)) j.2.2 := by
  have h := jetBox_lift qG hqG e p (e.symm j)
  rw [e.apply_symm_apply] at h
  exact h.symm

theorem jointCell_diameter (cell : α × β → JetIndex d J₀ × G → C) {B : ℕ}
    (hdiam : ∀ r x y, cell r x = cell r y → ∀ j,
      (singleFreq (qG r) x j - singleFreq (qG r) y j).natAbs ≤ B) :
    ∀ p q, jointCell qG hqG e J₀ cell p = jointCell qG hqG e J₀ cell q → ∀ j,
      (jetFrequency e p j - jetFrequency e q j).natAbs ≤ B := by
  intro p q h j
  rw [jetFrequency_singleFreq qG hqG e J₀ p, jetFrequency_singleFreq qG hqG e J₀ q]
  exact hdiam (j.1,j.2.1) _ _ (congrFun h (j.1,j.2.1)) j.2.2

#print axioms jointCell_diameter
end
end Q484.TraceNext

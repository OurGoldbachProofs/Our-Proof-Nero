import Q484.Upper.AssignedData

namespace Q484.Upper.AssignedData
open Q484.Spectral Polynomial
open scoped Classical
noncomputable section

variable {s d t : ℕ} {φ : SiteTensor s d t → ℝ} {a : ℝ} {cost : ℕ → ℝ}
    {p : ChainEntries s d t → GaussianInt[X]}

def reweighted (D : AssignedData φ a cost p) (q : GaussianInt[X]) :
    ChainEntries s d t → GaussianInt[X] :=
  letI := D.finI
  letI := D.finH
  letI := D.decI
  letI := D.decH
  weightedChain q (fun w j => assignedPolynomial (D.c w j) (D.P w j) (D.Q w j)) D.L D.R

set_option maxHeartbeats 2000000 in
def reweight (D : AssignedData φ a cost p) (q : GaussianInt[X]) :
    AssignedData φ a cost (D.reweighted q) :=
  { D with q := q, eq := rfl }

@[simp] theorem reweighted_zero (D : AssignedData φ a cost p) :
    D.reweighted 0 = 0 := by
  funext j
  simp [reweighted, weightedChain]

@[simp] theorem reweighted_self (D : AssignedData φ a cost p) :
    D.reweighted D.q = p := D.eq.symm

/-- A dummy index uses the same dimensions and both endpoint maps.
The zero scalar annihilates even a chain of tensor degree zero. -/
def dummy (D : AssignedData φ a cost p) :
    AssignedData φ a cost (0 : ChainEntries s d t → GaussianInt[X]) :=
  D.reweighted_zero ▸ D.reweight 0

def gated (D : AssignedData φ a cost p) (ok : Prop) [Decidable ok] :
    AssignedData φ a cost (if ok then p else 0) := by
  by_cases h : ok
  · rw [if_pos h]
    exact D
  · rw [if_neg h]
    exact D.dummy

end
end Q484.Upper.AssignedData

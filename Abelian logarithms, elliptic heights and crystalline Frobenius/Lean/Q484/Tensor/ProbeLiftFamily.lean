import Q484.Tensor.ProbeLift

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {r R : ℕ} {J A : Type} [Fintype A]
  {P : J → FixedPorts r R} {U : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (d : PortChoice U g)

def probeTensor (x : ∀ s, latticeSiteAlphabet U s) : ℂ :=
  latticeCellMatrix d (latticeCellEquiv d x).1 (latticeCellEquiv d x).2

theorem probeTensor_ne : probeTensor d ≠ 0 := by
  intro h
  have he := congrFun h ((latticeCellEquiv d).symm (0,0))
  simp [probeTensor, latticeCellMatrix, portGate] at he

theorem probeLiftFamily [Fintype J] (E Z G : CellArray c ℝ)
    (o : Fin r → Fin R) (i : Fin (R^3)) (j : Fin 3)
    (x : ∀ s, latticeSiteAlphabet (Sum.elim P U) s) :
    latticeCellFamily (probeJoin c d) (probeLift c d E) (probeLift c d Z)
      (probeLift c d G) o i j x =
    latticeCellFamily c E Z G o i j (fun s => (probeAlphabet P U s (x s)).1) *
      probeTensor d (fun s => (probeAlphabet P U s (x s)).2) := by
  have h (V : CellArray c ℝ) :
      latticeCellArray (probeJoin c d) (probeLift c d V) x =
      latticeCellArray c V (fun s => (probeAlphabet P U s (x s)).1) *
        probeTensor d (fun s => (probeAlphabet P U s (x s)).2) :=
    probeLift_entry c d V (latticeCellEquiv (probeJoin c d) x).1
      (latticeCellEquiv (probeJoin c d) x).2
  fin_cases j
  · exact h Z
  · exact h E
  · exact h G

end
end Q484.Tensor

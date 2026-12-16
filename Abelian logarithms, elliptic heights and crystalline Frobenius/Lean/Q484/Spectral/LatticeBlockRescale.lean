import Q484.Spectral.LatticeProductDef
import Q484.Spectral.LatticeLocations
import Q484.Spectral.SystemIncidence

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

theorem sweepCellValueWith {C I S : Type} [Fintype C] [Fintype I] [Fintype S]
    {l u : ℝ} (p : ↥(sweepProfiles C I l u)) (P : C → OrdinarySystem S)
    (D : S → Type) [∀ i, Fintype (D i)] (V : C → I → Fin 3 → (∀ i, D i) → ℂ)
    (a : C → ℝ) (c : C) (F : ∀ s, Fintype (I → D s)) :
    a c * (log (@OrdinarySystem.value S _ (P c) (fun s => I → D s) F
      (∑ x ∈ sweepLocalWords I (p.val c), sweepCellTensor D (V c) x)) / log 2) =
    sweepCellValue p P D V a c := by
  revert F
  let F₀ := fun s => (inferInstance : Fintype (I → D s))
  intro F
  have he : F = F₀ := Subsingleton.elim _ _
  subst F
  rfl

attribute [local instance] FixedPorts.positive LatticePorts.positive

theorem latticeBlockRescale {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (E Z G : CellArray c ℝ) (l u : ℝ)
    (p : GridProfile r R l u) (H : OrdinarySystem ↥(latticeLocations P))
    (Q : (Fin r → Fin R) → OrdinarySystem (Fin r)) (t : (Fin r → Fin R) → ℝ)
    {a : ℝ}
    (rescale : ∀ o (B : (∀ s, latticeBlockAlphabet P s) → ℂ), B ≠ 0 →
      a * (log (H.placed (latticeLocation P o) (latticeBlockAlphabet P) B) / log 2) ≤
        t o * (log ((Q o).value (latticeBlockAlphabet P) B) / log 2) / R)
    (o : Fin r → Fin R) (ho : latticeCellBlock c E Z G l u p o ≠ 0) :
    a * (log (H.placed (latticeLocation P o) (latticeBlockAlphabet P)
      (latticeCellBlock c E Z G l u p o)) / log 2) ≤
    sweepCellValue p Q (latticeSiteAlphabet P) (latticeCellFamily c E Z G) t o / R := by
  have he := sweepCellValueWith p Q (latticeSiteAlphabet P) (latticeCellFamily c E Z G) t o
    (fun s => (inferInstance : Fintype (latticeBlockAlphabet P s)))
  exact (rescale o _ ho).trans (div_le_div_of_nonneg_right he.le (Nat.cast_nonneg R))

end
end Q484.Spectral


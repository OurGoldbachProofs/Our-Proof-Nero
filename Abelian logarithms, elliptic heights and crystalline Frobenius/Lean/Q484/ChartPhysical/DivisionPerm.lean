import Q484.MixedFull.SignedSample
import Q484.FourierCut.GridShiftPhase
import Q484.Readout.ShiftGlobal

namespace Q484.ChartPhysical
open Q484.Mixed Q484.FourierCut Q484.Readout Q484.Main Q484.Stopping
open scoped Classical Fin.CommRing
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {n N : ℕ} [NeZero N] {Γ E : Type} [Group Γ] [AddCommGroup E]
    [DistribMulAction Γ E]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ γ : Γ, γ • (N • Q) = N • Q)
local notation "dim₀" => Fintype.card (Fin 1 × Letter (Fin n))

private theorem flattenDivisionRow (y : FullGrid (Fin n) N) :
    (fun i => ((flattenOne n N y i).val : ZMod N)) =
      globalRow y.1.val y.2.1 y.2.2 ∘ targetLetter (flattenShift n) := by
  funext i
  exact (flattenShift_row y i).trans (shiftRow_global (flattenShift n) y i)

theorem divisionPerm (γ : Γ) (x : Multiplicative (Fin dim₀ → ZMod N)) :
    let e := (frequencyEquiv (divisionQ (N := N) (d := dim₀) ((),()))
      (divisionQ_bijective ((),()))).trans (flattenOne n N).symm
    let g := reindexUnit (targetLetter (flattenShift n)) (globalLetter label hi ho Q hf γ)
    flattenOne n N (fullGridPerm label hi ho Q hf γ (e x)) =
      residuePoint (g.val.mulVec x.toAdd) := by
  intro e g
  let y := e x
  have hy : flattenOne n N y = residuePoint x.toAdd :=
    (flattenOne n N).apply_symm_apply _
  have hx : x.toAdd = globalRow y.1.val y.2.1 y.2.2 ∘ targetLetter (flattenShift n) := by
    rw [← flattenDivisionRow, hy]
    funext i
    exact (ZMod.natCast_zmod_val (x.toAdd i)).symm
  have hrow : g.val.mulVec x.toAdd =
      fun i => ((flattenOne n N (fullGridPerm label hi ho Q hf γ y) i).val : ZMod N) := by
    unfold g
    rw [hx, reindexUnit_mulVec, globalLetter_fullGridPerm, flattenDivisionRow]
  rw [hrow]
  funext i
  apply Fin.ext
  exact ((ZMod.val_natCast N _).trans (Nat.mod_eq_of_lt
    (flattenOne n N (fullGridPerm label hi ho Q hf γ y) i).isLt)).symm

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.divisionPerm


import Q484.Katz.Family
import Q484.JointCrystal.Conclusion
import Q484.JointCrystal.ByDegree
import Q484.Crystal.ColumnCount

namespace Q484.Katz.ShortFamily
open MvPolynomial Q484.Crystal Q484.JointCrystal

variable {F K H : Type} [Field F] [Field K] [Algebra F K] [CharZero K] [CharZero F]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

noncomputable section
local instance : Fintype (Col Empty Empty) := colFintype Empty Empty
local instance : DecidableEq (Col Empty Empty) := Classical.typeDecidableEq _

private def unmark : Empty ⊕ (Fin 2 × Fin 2) → MarkIndex Empty Empty ⊕ (Fin 2 × Fin 2) :=
  Sum.elim Empty.elim Sum.inr

private theorem eval_unmark (p : MvPolynomial (Empty ⊕ (Fin 2 × Fin 2)) F)
    (M : Matrix (Fin 2) (Fin 2) K) (n : Empty → K) :
    aeval (markedEntries (0 : MarkIndex Empty Empty → K) M) (rename unmark p) =
      aeval (markedEntries n M) p := by
  have e : markedEntries (0 : MarkIndex Empty Empty → K) M ∘ unmark =
      markedEntries n M := by
    funext i
    rcases i with i | i
    · cases i
    · rfl
  rw [aeval_rename,e]

def physical (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : ShortFamily F K) : Prop :=
  ∀ x y, D.admissible x y → ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U.det ≠ 0 ∧
    PhysicalComparison H (0 : MarkIndex Empty Empty → K) (D.comparison x y) U

theorem sampling_of_physical (D : ShortFamily F K) (tr : D.transport)
    (hc : physical H D) : D.sampling := by
  intro x y ha p hp n z
  obtain ⟨U,hu,cmp⟩ := hc x y ha
  have hb := (tr x y ha).1
  have levels := physical_levels (0 : MarkIndex Empty Empty → K)
    (D.comparison x y) U hb hu cmp
  have tests := integerTests_of_levels (0 : MarkIndex Empty Empty → K)
    (D.comparison x y) hb levels
  rw [← eval_unmark p (fiveShears z) n]
  apply (kernel_iff hb tests (rename unmark p)).mp _ _ _ (fiveShears_det z)
  rw [eval_unmark p (D.comparison x y) Empty.elim]
  exact hp

def physicalByDegree (D : ShortFamily F K) : Prop :=
  ∀ x y, D.admissible x y → ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U.det ≠ 0 ∧
    PhysicalByDegree (0 : MarkIndex Empty Empty → K) (D.comparison x y) U

theorem sampling_of_physical_by_degree (D : ShortFamily F K) (tr : D.transport)
    (hc : D.physicalByDegree) : D.sampling := by
  intro x y ha p hp n z
  obtain ⟨U,hu,cmp⟩ := hc x y ha
  have hb := (tr x y ha).1
  have tests := integerTests_by_degree (0 : MarkIndex Empty Empty → K)
    (D.comparison x y) U hb hu cmp
  rw [← eval_unmark p (fiveShears z) n]
  apply (kernel_iff hb tests (rename unmark p)).mp _ _ _ (fiveShears_det z)
  rw [eval_unmark p (D.comparison x y) Empty.elim]
  exact hp

end
end Q484.Katz.ShortFamily

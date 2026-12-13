import SymSieve
import SymStationary
import SymTransferAE
import SymErgodic
import SymAvoid
import SymAvoidPos
import SymDefs
open Filter MeasureTheory Topology
open scoped Classical ENNReal
namespace SymPrime
def NoBias : Prop :=
  ∀ (P : Measure Ω) [IsProbabilityMeasure P], Ergodic (shift 1) P →
    (∀ᵐ ω ∂P, ω 0 = 0 ∧ Monotone ω) → Integrable (fun ω : Ω => ω 1) P →
    (∀ D r q M : ℕ, 0 < D → D + 1 < r → r < q → 0 < M →
      Tendsto (fun s => P {ω | near D r q M s ω}) atTop (𝓝 0)) →
    ∀ {R : Set ℕ}, Bohr R → ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 →
      ∀ B : ℝ, P {ω | bad R σ B ω} = 0

theorem noBias_ae (noBias : NoBias) {P : Measure Ω} [IsProbabilityMeasure P]
    (inv : MeasurePreserving (shift 1) P P)
    (mon : ∀ᵐ ω ∂P, ω 0 = 0 ∧ Monotone ω)
    (hi : Integrable (fun ω : Ω => ω 1) P) (hs : Sieve P)
    {R : Set ℕ} (hr : Bohr R) {σ : ℝ} (sg : σ=1 ∨ σ=-1) (B : ℝ) :
    ∀ᵐ ω ∂P, ¬ bad R σ B ω := by
  let I := {i : ℕ × ℕ × ℕ × ℕ // i.1 + 1 < i.2.1}
  let g : I → ℕ → Set Ω := fun i s => {ω | near i.val.1 i.val.2.1 i.val.2.2.1 i.val.2.2.2 s ω}
  refine ergodic_reduce inv (q := fun ω => ω 0 = 0 ∧ Monotone ω)
    (SymTransfer.measurableBad R σ B).compl mon hi (g:=g)
    (fun i j => near_measurable _ _ _ _ _) (fun i => hs.near_sum _ _ _ _ i.property) ?_
  intro ν prob erg vu int sums
  rw [ae_iff]
  simp only [not_not]
  refine noBias ν erg vu int ?_ hr sg B
  intro D r q M _ h _ _
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top (sums ⟨(D,r,q,M),h⟩)

theorem both_ae (noBias : NoBias) {P : Measure Ω} [IsProbabilityMeasure P]
    (inv : MeasurePreserving (shift 1) P P)
    (mon : ∀ᵐ ω ∂P, ω 0 = 0 ∧ Monotone ω)
    (hi : Integrable (fun ω : Ω => ω 1) P) (hs : Sieve P)
    {R : Set ℕ} (hr : Bohr R) : ∀ᵐ ω ∂P, bothSigns R ω := by
  have all (σ : ℝ) (sg : σ=1 ∨ σ= -1) : ∀ᵐ ω ∂P, ∀ B, ¬ bad R σ B ω := by
    have cnt : ∀ᵐ ω ∂P, ∀ N : ℕ, ¬ bad R σ (↑N) ω :=
      ae_all_iff.mpr (fun n => noBias_ae noBias inv mon hi hs hr sg n)
    filter_upwards [cnt] with ω h B u
    obtain ⟨n,hb⟩ := exists_nat_gt B
    exact h n (fun m => (u m).trans hb.le)
  filter_upwards [all 1 (.inl rfl), all (-1) (.inr rfl)] with ω a b B
  exact ⟨a B,b B⟩

#print axioms both_ae
end SymPrime

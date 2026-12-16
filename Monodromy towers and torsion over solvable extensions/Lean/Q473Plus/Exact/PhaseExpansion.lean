import Q473Plus.Exact.PhaseBlock
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
variable (T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)))
    [LieAlgebra.IsSemisimple ℚ_[p] T]
local notation "Idx" => SimpleIndex ℚ_[p] T
variable [Fintype (SimpleIndex ℚ_[p] T)]

theorem phase_expansion (d : Idx → ℤ) (x : T) (v : N → ℚ_[p]) :
    extendOperator P (atomScale (fun i => (p : ℚ_[p]) ^ d i) x).val v =
      ∑ i : Option Idx, (p : ℚ_[p]) ^ (i.elim 0 d) • phaseBlock P T i x v := by
  change phaseAction P T (atomScale (fun i => (p : ℚ_[p]) ^ d i) x) v = _
  rw [atom_scale_apply,map_sum,LinearMap.sum_apply,Fintype.sum_option]
  simp [phaseBlock,LinearMap.smul_apply]

theorem phase_fixed_sum (d : Idx → ℤ) (v : N → ℚ_[p]) :
    v = ∑ i : Option Idx, (p : ℚ_[p]) ^ (i.elim 0 d) •
      (match i with | none => v | some _ => 0) := by
  rw [Fintype.sum_option]
  simp

theorem phase_rates (q : ℕ) (d : ℕ → Idx → ℤ)
    (rate : ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
      ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n) :
    ∃ (r : Option Idx → ℚ) (c : Option Idx → ℕ → ℚ), r none = 0 ∧
      (∀ i, 0 < r (some i)) ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, Function.Periodic (c i) q) ∧
      ∀ i : Option Idx, ∀ᶠ n in atTop, ((i.elim 0 (d n) : ℤ) : ℚ) = r i * 2^n + c i n := by
  choose r c hr hc hd using rate
  refine ⟨fun i => i.elim 0 r,fun i => i.elim (fun _ => 0) c,rfl,hr,?_,?_,?_⟩
  · rintro (_|i)
    · exact le_rfl
    · exact (hr i).le
  · rintro (_|i)
    · exact fun _ => rfl
    · exact hc i
  · rintro (_|i)
    · simp
    · exact hd i
end Q473Plus.Exact

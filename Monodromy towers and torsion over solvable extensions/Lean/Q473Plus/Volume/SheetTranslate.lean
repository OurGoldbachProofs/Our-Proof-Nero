import Q473Plus.Volume.MonodromyBranch
import Q473Plus.Volume.Primitive

namespace Q473Plus.Volume.Cartier
open Multiplicative

variable {r : ℕ} {S : Type} (ρ : Multiplicative (Fin r → ℤ) →* Equiv.Perm S)
    (x : S) (v : Fin r → ℕ)

theorem sheetLattice_translate (a : Fin r → ℤ) :
    sheetLattice ρ (ρ (Multiplicative.ofAdd a) x) = sheetLattice ρ x := by
  ext w
  change ρ (Multiplicative.ofAdd w) (ρ (Multiplicative.ofAdd a) x) =
    ρ (Multiplicative.ofAdd a) x ↔ ρ (Multiplicative.ofAdd w) x = x
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_comm, map_mul, Equiv.Perm.mul_apply]
  exact (ρ (Multiplicative.ofAdd a)).injective.eq_iff

theorem sheet_period_of_translate (a : Fin r → ℤ) :
    Function.minimalPeriod (ρ (Multiplicative.ofAdd (fun i => (v i : ℤ))))
      (ρ (Multiplicative.ofAdd a) x) = windingIndex (sheetLattice ρ x) v := by
  rw [sheet_period, sheetLattice_translate]
  rfl

theorem finite_sheet_quotient [Finite S] :
    Finite ((Fin r → ℤ) ⧸ sheetLattice ρ x) := by
  classical
  let f : ((Fin r → ℤ) ⧸ sheetLattice ρ x) → S :=
    fun q => ρ (Multiplicative.ofAdd q.out) x
  apply Finite.of_injective f
  intro a b h
  have h' : a.out - b.out ∈ sheetLattice ρ x := by
    change ρ (Multiplicative.ofAdd (a.out - b.out)) x = x
    rw [sub_eq_neg_add, ofAdd_add, ofAdd_neg, map_mul, map_inv, Equiv.Perm.mul_apply]
    change ρ (Multiplicative.ofAdd a.out) x = ρ (Multiplicative.ofAdd b.out) x at h
    rw [h, ← Equiv.Perm.mul_apply, inv_mul_cancel]
    rfl
  have he := (QuotientAddGroup.eq_zero_iff _).mpr h'
  change QuotientAddGroup.mk' (sheetLattice ρ x) (a.out - b.out) = 0 at he
  rw [map_sub, sub_eq_zero] at he
  exact a.out_eq.symm.trans (he.trans b.out_eq)

end Q473Plus.Volume.Cartier

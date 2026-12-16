import Q473Plus.Volume.MonodromyBranch
import Q473Plus.Volume.DiscTower

open Fin.CommRing
namespace Q473Plus.Volume.Cartier

variable {r : ℕ} {S C : Type} (ρ : Multiplicative (Fin r → ℤ) →* Equiv.Perm S)
    (v : Fin r → ℤ) {e deg : C → ℕ} [∀ c, NeZero (e c)]
    (E : (Σ c, Fin (e c) × Fin (deg c)) ≃ S)
    (step : ∀ c i j, ρ (Multiplicative.ofAdd v) (E ⟨c, i, j⟩) = E ⟨c, i+1, j⟩)

include step in
theorem disc_lattice_index (c : C) (i : Fin (e c)) (j : Fin (deg c)) :
    addOrderOf (v : (Fin r → ℤ) ⧸ sheetLattice ρ (E ⟨c, i, j⟩)) = e c := by
  let σ := ρ (Multiplicative.ofAdd v)
  have orbit (a : ℕ) : (σ ^ a) (E ⟨c, i, j⟩) = E ⟨c, i + (a : Fin (e c)), j⟩ := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      dsimp only [σ]
      rw [step, Nat.cast_succ, add_assoc]
  rw [← sheet_period]
  apply Nat.dvd_antisymm
  · apply Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
    change σ^[e c] (E ⟨c, i, j⟩) = E ⟨c, i, j⟩
    rw [← Equiv.Perm.coe_pow, orbit, Fin.natCast_self, add_zero]
  · let n := Function.minimalPeriod σ (E ⟨c, i, j⟩)
    have h : (σ ^ n) (E ⟨c, i, j⟩) = E ⟨c, i, j⟩ := by
      rw [Equiv.Perm.coe_pow]
      exact Function.isPeriodicPt_minimalPeriod σ _
    rw [orbit] at h
    have hpair : (i + (n : Fin (e c)), j) = (i, j) :=
      eq_of_heq (Sigma.mk.inj (E.injective h)).2
    have hz : (n : Fin (e c)) = 0 := add_eq_left.mp (congrArg Prod.fst hpair)
    exact Nat.dvd_of_mod_eq_zero (by simpa using congrArg Fin.val hz)

include step in
theorem selected_iff_disc [Finite S] [Fintype C] {G ι : Type} [Group G]
    (T : G) (length : ℚ) (hl : 0 ≤ length) (ε : ℚ)
    (label : ε * length < 1 → ι)
    (c : C) (i : Fin (e c)) (j : Fin (deg c)) :
    (monodromyBranch ρ (E ⟨c, i, j⟩) v T length hl ε label).selected ↔
      c ∈ discMarked T ((ε * length : ℚ) : ℝ) e := by
  classical
  change MarkedIndex (orderOf T) ((ε * length : ℚ) : ℝ)
    (Function.minimalPeriod (Equiv.addLeft
      (v : (Fin r → ℤ) ⧸ sheetLattice ρ (E ⟨c, i, j⟩))) 0) ↔ _
  rw [ray_translation_period, disc_lattice_index ρ v E step c i j]
  simp [discMarked]

end Q473Plus.Volume.Cartier

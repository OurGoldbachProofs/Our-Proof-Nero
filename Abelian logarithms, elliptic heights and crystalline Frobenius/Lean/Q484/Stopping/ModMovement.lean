import Q484.Stopping.Reduction

namespace Q484.Stopping

variable {κ : Type*} [Fintype κ]

/-- The actual image of integral solutions, even at exceptional primes. -/
def reducedEquationLattice (p : ℕ) (F : Set (κ → ℤ)) :
    Submodule (ZMod p) (κ → ZMod p) where
  carrier := {x | ∃ v : κ → ℤ, (∀ f ∈ F, ∑ i, f i * v i = 0) ∧
    (fun i => (v i : ZMod p)) = x}
  zero_mem' := by
    refine ⟨0, ?_, ?_⟩
    · intro f _; simp
    · funext i; simp
  add_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    refine ⟨v + w, ?_, ?_⟩
    · intro f hf
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv f hf, hw f hf, add_zero]
    · funext i; simp
  smul_mem' := by
    rintro a _ ⟨v, hv, rfl⟩
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨fun i => z * v i, ?_, ?_⟩
    · intro f hf
      calc
        _ = z * ∑ i, f i * v i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
        _ = 0 := by rw [hv f hf, mul_zero]
    · funext i; simp [smul_eq_mul]

theorem reduced_movement (p : ℕ) [Fact p.Prime] (F : Set (κ → ℤ))
    (A : Matrix κ κ ℤ) (v g : κ → ℤ)
    (hv : ∀ f ∈ F, ∑ i, f i * v i = 0) (hg : g ∈ F)
    (hp : ¬ p ∣ (∑ i, g i * A.mulVec v i).natAbs) :
    ∃ x ∈ reducedEquationLattice p F,
      (A.map (Int.castRingHom (ZMod p))).mulVec x ∉ reducedEquationLattice p F := by
  refine ⟨fun i => (v i : ZMod p), ⟨v, hv, rfl⟩, ?_⟩
  rintro ⟨w, hw, h⟩
  have he : (fun i => (w i : ZMod p)) = fun i => (A.mulVec v i : ZMod p) := by
    rw [h]
    funext i
    simp [Matrix.mulVec, dotProduct]
  have hz : ((∑ i, g i * A.mulVec v i : ℤ) : ZMod p) = 0 := by
    rw [← integralForm_int_cast, ← he, integralForm_int_cast, hw g hg, Int.cast_zero]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  apply hp
  simpa using Int.natAbs_dvd_natAbs.mpr hd

end Q484.Stopping

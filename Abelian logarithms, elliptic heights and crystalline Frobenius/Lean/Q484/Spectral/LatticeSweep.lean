import Q484.Spectral.SweepChecks
import Q484.Spectral.Flux

namespace Q484.Spectral
noncomputable section

variable {r R : ℕ} {sites : Finset (Fin r)} {star : Fin r}

def sweepScore (R : ℕ) (sites : Finset (Fin r)) (g : Fin r → ℝ)
    (y : ↥(reachedChecks R sites)) : ℝ := latticePoint g 0 y.val

def latticeSource (m : ℕ) (g : Fin r → ℝ) (hs : star ∈ sites)
    (hg : ∀ j ∈ sites, j ≠ star → g j < g star)
    (free : ∀ j : ↥(sites.erase star), ↥(freeChecks R sites j.val) → ZMod m)
    (y : ↥(reachedChecks R sites)) (j : ↥(sites.erase star)) :
    ZMod m ⊕ {z : ↥(reachedChecks R sites) //
      sweepScore R sites g y < sweepScore R sites g z} := by
  classical
  by_cases h : y.val ∈ suppliedChecks R j.val
  · have hex : ∃ o : Fin r → Fin R, checkAt j.val o = y.val := by
      obtain ⟨o, _, ho⟩ := Finset.mem_image.mp h
      exact ⟨o, ho⟩
    let o := Classical.choose hex
    have ho : checkAt j.val o = y.val := Classical.choose_spec hex
    have hz : checkAt star o ∈ reachedChecks R sites :=
      Finset.mem_biUnion.mpr ⟨star, hs, Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩⟩
    refine Sum.inr ⟨⟨checkAt star o, hz⟩, ?_⟩
    change latticePoint g 0 y.val < latticePoint g 0 (checkAt star o)
    rw [← ho, latticePoint_checkAt, latticePoint_checkAt]
    have hj := hg j.val (Finset.mem_erase.mp j.property).2
      (Finset.mem_erase.mp j.property).1
    linarith
  · exact Sum.inl (free j ⟨y.val, Finset.mem_sdiff.mpr ⟨y.property,h⟩⟩)

theorem latticeSweep_unique (m : ℕ) (g : Fin r → ℝ) (hs : star ∈ sites)
    (hg : ∀ j ∈ sites, j ≠ star → g j < g star)
    (free : ∀ j : ↥(sites.erase star), ↥(freeChecks R sites j.val) → ZMod m)
    (outCell outCheck : ↥(reachedChecks R sites) → Equiv.Perm (ZMod m))
    (inCell inCheck : ↥(reachedChecks R sites) → ↥(sites.erase star) → Equiv.Perm (ZMod m)) :
    ∃! word : ↥(reachedChecks R sites) → ZMod m, ∀ y,
      outCheck y (outCell y (word y)) +
        (∑ j : ↥(sites.erase star), inCheck y j (inCell y j
          ((latticeSource m g hs hg free y j).elim id (fun z => word z.val)))) = 0 :=
  modular_sweep_unique m (sweepScore R sites g) (latticeSource m g hs hg free)
    outCell outCheck inCell inCheck

end
end Q484.Spectral

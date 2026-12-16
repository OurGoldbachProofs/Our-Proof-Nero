import Q484.Spectral.LatticeSweep
import Q484.Spectral.SweepSupport

namespace Q484.Spectral
noncomputable section
open scoped Classical

/-- One shared index in a chamber, with independent endpoint permutations
in all parallel copies. -/
structure LatticePorts (r R : ℕ) (g : Fin r → ℝ) where
  m : ℕ
  [positive : NeZero m]
  sites : Finset (Fin r)
  star : Fin r
  mem : star ∈ sites
  largest : ∀ j ∈ sites, j ≠ star → g j < g star
  outCell : Fin (R ^ 3) → ↥(reachedChecks R sites) → Equiv.Perm (ZMod m)
  outCheck : Fin (R ^ 3) → ↥(reachedChecks R sites) → Equiv.Perm (ZMod m)
  inCell : Fin (R ^ 3) → ↥(reachedChecks R sites) → ↥(sites.erase star) →
    Equiv.Perm (ZMod m)
  inCheck : Fin (R ^ 3) → ↥(reachedChecks R sites) → ↥(sites.erase star) →
    Equiv.Perm (ZMod m)

attribute [local instance] LatticePorts.positive

variable {r R : ℕ} {g : Fin r → ℝ} {A : Type*} (D : A → LatticePorts r R g)

abbrev latticeInputs :=
  ∀ a : A, Fin (R ^ 3) → ∀ j : ↥((D a).sites.erase (D a).star),
    ↥(freeChecks R (D a).sites j.val) → ZMod (D a).m

abbrev latticeWords :=
  ∀ a : A, Fin (R ^ 3) → ↥(reachedChecks R (D a).sites) → ZMod (D a).m

abbrev latticeOutputs :=
  ∀ a : A, Fin (R ^ 3) → ↥(freeChecks R (D a).sites (D a).star) → ZMod (D a).m

def latticeValid (input : latticeInputs D) (word : latticeWords D) : Prop :=
  ∀ a k y,
    (D a).outCheck k y ((D a).outCell k y (word a k y)) +
      (∑ j : ↥((D a).sites.erase (D a).star),
        (D a).inCheck k y j ((D a).inCell k y j
          ((latticeSource (D a).m g (D a).mem (D a).largest (input a k) y j).elim
            id (fun z => word a k z.val)))) = 0

/-- At a missing distinguished neighbor the solved symbol is exposed. -/
def latticeOutput (_ : latticeInputs D) (word : latticeWords D) : latticeOutputs D :=
  fun a k y => word a k ⟨y.val, (Finset.mem_sdiff.mp y.property).1⟩

theorem latticeWords_unique (input : latticeInputs D) :
    ∃! word, latticeValid D input word := by
  have h := fun a k => latticeSweep_unique (D a).m g (D a).mem (D a).largest
    (input a k) ((D a).outCell k) ((D a).outCheck k) ((D a).inCell k) ((D a).inCheck k)
  refine ⟨fun a k => Classical.choose (h a k).exists,
    fun a k => Classical.choose_spec (h a k).exists, ?_⟩
  intro word hw
  funext a k
  exact (h a k).unique (hw a k) (Classical.choose_spec (h a k).exists)

variable [Fintype A] {L : Type*} [Fintype L]
  (sign : latticeInputs D → latticeWords D → L → Bool)

/-- Appendix B, lines 5146–5164. All indices and copies are kept separate,
including checks that project to coincident geometric locations. -/
def latticeSupportEquiv :
    {p : latticeInputs D × latticeOutputs D //
      sweepCoefficient (latticeValid D) (latticeOutput D) sign p.1 p.2 ≠ 0} ≃
        latticeInputs D :=
  sweepSupportEquiv (latticeValid D) (latticeOutput D) sign (latticeWords_unique D)

end
end Q484.Spectral

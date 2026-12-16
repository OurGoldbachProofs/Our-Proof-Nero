import Q484.Smooth.AffineAlphabet
import Q484.Smooth.PhaseProducts

namespace Q484.Smooth

variable {k : ℕ} {W A E V : Type*} [Fintype A]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    (l : W → A → Fin k → (E →ₗ[ℂ] ℂ)) (v : W → A → V)
    (b g : W → Fin k → E)

noncomputable def physicalCoefficient (c : ↥(Finset.univ : Finset (Finset (Fin k))))
    (w : W) : V :=
  affineCoefficient (phaseProducts (l w) (v w)) (b w) (g w) c

theorem physicalCoefficient_full (z : V)
    (hz : ∀ w, (∑ a, (∏ j, l w a j (g w j)) • v w a) = z) :
    physicalCoefficient l v b g ⟨Finset.univ, Finset.mem_univ _⟩ = fun _ => z := by
  funext w
  rw [physicalCoefficient, affineCoefficient_full, phaseProducts_apply, hz]

theorem physicalCoefficient_active (active : Finset A) (z : V)
    (hoff : ∀ w a, a ∉ active → ∃ j, l w a j (g w j) = 0)
    (hon : ∀ w, (∑ a ∈ active, (∏ j, l w a j (g w j)) • v w a) = z) :
    physicalCoefficient l v b g ⟨Finset.univ, Finset.mem_univ _⟩ = fun _ => z := by
  apply physicalCoefficient_full
  intro w
  refine Eq.trans ?_ (hon w)
  symm
  apply Finset.sum_subset (Finset.subset_univ active)
  intro a _ ha
  obtain ⟨j,hj⟩ := hoff w a ha
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_smul]

theorem physicalCoefficient_sum (x : Fin k → ℂ) :
    (∑ c : ↥(Finset.univ : Finset (Finset (Fin k))),
      (∏ j ∈ c.val, x j) • physicalCoefficient l v b g c) =
      fun w => ∑ a, (∏ j, (x j * l w a j (g w j) + l w a j (b w j))) • v w a := by
  funext w
  simp only [Finset.sum_apply, Pi.smul_apply, physicalCoefficient,
    affineCoefficient_sum, phaseProducts_apply, map_add, map_smul, smul_eq_mul]

theorem physicalAlphabet {Y : Type*} [DecidableEq Y] [Fintype Y]
    (N : ℕ) [NeZero N] (T : (W → V) → Matrix Y Y ℂ) :
    selectionAlphabet N Finset.univ (physicalCoefficient l v b g) T =
      blockAlphabet N (fun s : Finset (Fin k) => fun i =>
        T (signedPhase (fun x w =>
          ∑ a, (∏ j, (x j * l w a j (g w j) + l w a j (b w j))) • v w a)
          s (fun r => (i r).val))) := by
  unfold selectionAlphabet
  simp only [physicalCoefficient_sum]

end Q484.Smooth

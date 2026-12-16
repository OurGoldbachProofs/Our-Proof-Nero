import Q484.JointCrystal.CurveMixedScheme
import Q484.JointCrystal.CurveFieldBudget
import Q484.JointCrystal.CurveDivisionLift
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Geometry Q484.Readout Q484.Mixed Q484.Height Q484.Quant

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]

set_option maxHeartbeats 1200000 in
theorem curve_actual_field_cost
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (R : schemePoints G (fieldSource K))
    (A B : AbelianVariety K)
    (good : ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors))
    (M : ℕ → IntermediateField K L)
    [∀ t, NumberField (M t)] [∀ t, IsGalois K (M t)] [∀ t, FiniteDimensional K (M t)]
    [∀ t, IsScalarTower ℚ K (M t)]
    (N m : ℕ → ℕ) [∀ t, NeZero (N t)] (k b : ℕ)
    (hm : Tendsto m atTop atTop) (hn : ∀ t, N t ≤ m t ^ k)
    (hd : ∀ t, Module.finrank K (M t) ≤ N t ^ b)
    (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
    (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
    (ker : ∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
      divStabilizer K L (N t) (0 : fieldRows B.variety L) ⊓
      divStabilizer K L (N t) (0 : fieldRows A.variety L))
    (fw : ∀ t T, fwDifferentBound K (M t) T) :
    ∃ C : ℝ, ∀ᶠ t in atTop, 0 < m t ∧ C ≤ (m t : ℝ) ∧
      (Module.finrank ℚ (M t) : ℝ) + Q484.Division.rootDiscr (M t) ≤
        C * ((m t ^ k : ℕ) : ℝ) ^ (b + 1) ∧
      Real.logb 2 (Module.finrank ℚ (M t) : ℝ) +
      Real.logb 2 |(NumberField.discr (M t) : ℝ)| / (Module.finrank ℚ (M t) : ℝ) ≤
      ((2 * (k * (b + 1) + 1) : ℕ) : ℝ) * Real.logb 2 (m t : ℝ) := by
  obtain ⟨S,hS,hu⟩ := good
  refine ⟨divisionBoundConstant K S,?_⟩
  have grow : Tendsto (fun t => (m t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    grow.eventually (eventually_ge_atTop (divisionBoundConstant K S))] with t hpos hc
  have mul : N t • towerPoints K (M t) L G (Q t) = restrictPoints G (fieldPointArrow K L) R := by
    rw [← map_nsmul,hQ]
    have h : towerArrow K (M t) L ≫ fieldPointArrow K (M t) = fieldPointArrow K L := by
      apply Over.OverMorphism.ext
      exact Over.w (towerArrow K (M t) L)
    change Additive.ofMul (towerArrow K (M t) L ≫ fieldPointArrow K (M t) ≫ R.toMul) =
      Additive.ofMul (fieldPointArrow K L ≫ R.toMul)
    rw [← Category.assoc,h]
  have bound := division_bound_of_unramified K (M t) S (N t) b
    (NeZero.pos _) (hd t) inferInstance hS (hu (N t) (NeZero.pos _) _ mul (M t) (ker t)) (fw t _)
  have poly := bound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg (N t)) (Nat.cast_le.mpr (hn t)) (b+1))
    (divisionBoundConstant_pos K S).le)
  exact ⟨hpos,hc,poly,division_binary_cost (M t) hpos hc poly⟩

end Q484.JointCrystal


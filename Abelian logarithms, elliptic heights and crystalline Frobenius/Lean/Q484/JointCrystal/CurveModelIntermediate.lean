import Q484.JointCrystal.ActualCurveModels
import Q484.JointCrystal.CurveFieldInstances
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Q484.Geometry
namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Upper Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {k : ℕ}
local notation "Wrd" => FrameWord I (PairIndex I)

theorem CurveNodeModels.of_intermediate [Fintype I]
    (e₀ : ℤ) (e : Wrd k) (x : Wrd k → ℂ)
    (initial : Set (Wrd k → ℤ)) (k₀ b d : ℕ) (j q : ℕ → ℕ) (P : ℕ → Finset ℕ)
    [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (a : ℝ) (ha : 1 / (b : ℝ) ≤ a)
    {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [Algebra K L] [IsAlgClosure K L]
    (M : ℕ → IntermediateField K L)
    (hM : ∀ t, FiniteDimensional K (M t)) (hn : ∀ t, Normal K (M t))
    (G B B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    [GrpObj B₀] [IsCommMonObj B₀] (R : schemePoints G (Over.mk (𝟙 (Spec (.of K))))) :
    letI : ∀ t, FiniteDimensional K (M t) := hM
    letI : ∀ t, Normal K (M t) := hn
    letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
    letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
    letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
    letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
    let F := fun r => stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (Q484.Main.sampledIndex (F r) (P r) (q r))^k₀
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ [∀ r, NeZero (N r)] (hd : ∀ r, ∀ l : ↥(P r), l.val ∣ N r)
      (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
      (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R),
    ∀ (valid : (∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t)) →
      (∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t)) →
      (∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)) → Prop),
      CurveBases G B B₀ I k e₀ R (fun t => ↥(M t)) N Q hQ P hd valid →
      (∀ (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
         (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
         (c : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
      valid β₀ β c →
      ∀ (C : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (Wrd k → ZMod l.val))
        (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (C r l)), ∀ᶠ r in atTop, ∀ (haux : q r ∣ N r)
          (z : ∀ l : ↥(P r), C r l →ₗ[ZMod l.val] W r l),
          Nonempty (NodeOrbitData e (P r) haux (hd r) (F r) (C r) (h r)
            (wordRepresentation k (columnProduct (columnLinear (N r) _ (Q r) (hQ r)
              (fun g : M r ≃ₐ[K] M r => smul_extendPoints g R) (c r)) (doublePure (N r) (β₀ r) (β r))))
            (Q484.Scales.count b r (j r)) (window b r (j r)) z
            ((degree b r (j r) : ℝ)^(-a)))) →
      Nonempty (CurveNodeModels e₀ e x initial k₀ b d j q P) := by
  letI : ∀ t, FiniteDimensional K (M t) := hM
  letI : ∀ t, Normal K (M t) := hn
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  intro F N W inst hd Q hQ valid bases nodes
  exact CurveNodeModels.of_curveBases (K := K) (L := fun t => ↥(M t))
    e₀ e x initial k₀ b d j q P a ha G B B₀ R hd Q hQ valid bases nodes

end Q484.JointCrystal

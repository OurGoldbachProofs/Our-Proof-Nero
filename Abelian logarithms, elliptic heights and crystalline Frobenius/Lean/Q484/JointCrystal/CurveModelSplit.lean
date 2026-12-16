import Q484.JointCrystal.CurveModelValue
import Q484.Upper.Actual

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Crystal Q484.Quant MvPolynomial
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096


open Q484.Upper
set_option synthInstance.maxSize 4096

theorem curveModelSplit
    {F K : Type} [Field F] [Field K] [Algebra F K]
  (Y D A : Over (Spec (.of F))) [GrpObj Y] [GrpObj D] [GrpObj A]
  [IsCommMonObj Y] [IsCommMonObj D] [IsCommMonObj A]
  (N : ℕ) [NeZero N] (P : (schemePoints Y (Over.mk (fieldSpecMap F K))))
  (fixed : ∀ g : K ≃ₐ[F] K, g • P = P)
  [NumberField F] [NumberField K] [IsScalarTower ℚ F K]
  {I X J : Type} [LinearOrder I] (Q : (schemePoints Y (Over.mk (fieldSpecMap F K)))) (hQ : N • Q = P)
  (b : killedBy N ((schemePoints Y (Over.mk (fieldSpecMap F K)))) ≃+ TorsionCoords I N)
  (β₀ : killedBy N ((schemePoints D (Over.mk (fieldSpecMap F K)))) ≃+ (ZMod N × ZMod N))
  (β : killedBy N ((schemePoints A (Over.mk (fieldSpecMap F K)))) ≃+ (ZMod N × ZMod N))

  (τ : K →ₐ[ℚ] ℂ) [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {Ξ : Type} (k : ℕ)
    (S W : AddSubgroup (MarkWord I (PairIndex I) k → ZMod N)) (R : ℕ)
    (used : Ξ → Prop) (num den : Ξ → X → X → MvPolynomial J F)
    (a : Ξ → J → CurveModelCoordinate Y D A) (x : Ξ → J → Col I (PairIndex I) → ZMod N)
    (U E : (K ≃ₐ[F] K) → Ξ → Matrix X X ℂ) (B α : ℝ) :
    let C := curveModelDecode N P Q hQ b β₀ β
    let action := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let Z := fun l (v : J → Col I (PairIndex I) → ZMod N) =>
      curveModelLetters (num l) (den l) (fun i => curveModelValue Y D A N P (a l i) (C (v i)))
    let V := fun g l => (Z l (fun i => action g (x l i))).map τ - E g l
    (∀ g, g ≠ 1 → FrequencyBudget
      (S.map (curveModelMatrix N P Q hQ fixed b β₀ β k g).mulVecLin.toAddMonoidHom) W R →
      ∀ l, used l → ∀ i j, ‖U g l i j‖ ≤ B ∧ ‖V g l i j‖ ≤ B ∧
        ‖V g l i j - U g l i j‖ ≤ α) →
    ∃ ε : (K ≃ₐ[F] K) → Ξ → Matrix X X ℂ, ∀ g, g ≠ 1 → FrequencyBudget
      (S.map (wordRepresentation k action g).toAddEquiv.toAddMonoidHom) W R →
      ∀ l, used l → (Z l (x l)).map (orbitEmbedding τ g) = U g l + E g l + ε g l ∧
        ∀ i j, ‖U g l i j‖ ≤ B ∧ ‖U g l i j + ε g l i j‖ ≤ B ∧ ‖ε g l i j‖ ≤ α := by
  intro C action Z V h
  refine ⟨fun g l => V g l - U g l, ?_⟩
  intro g hg good l hl
  rw [curveModelSubgroup N P Q hQ fixed b β₀ β k g S] at good
  constructor
  · have orbit : (Z l (x l)).map (orbitEmbedding τ g) =
        (Z l (fun i => action g (x l i))).map τ :=
      curveModelMatrix_orbit Y D A N P fixed Q hQ b β₀ β τ g (num l) (den l) (a l) (x l)
    rw [orbit]
    dsimp only [V]
    abel
  · intro i j
    obtain ⟨hu,hv,hd⟩ := h g hg good l hl i j
    refine ⟨hu, ?_, hd⟩
    change ‖U g l i j + (V g l i j - U g l i j)‖ ≤ B
    rw [add_comm, sub_add_cancel]
    exact hv

end
end Q484.JointCrystal

import Q473Plus.Elliptic.FiniteAdelic
import Q473Plus.Surface.AdelicFour
import Q473Plus.Exact.SurfaceFromFree
import Q473Plus.Surface.LeastPeriod
namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact Matrix Filter
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (C : ∀ (l : ℕ) [Fact l.Prime], LayerCoordinates l (Fin 4) A.Points)
  (polar : ∀ (l : ℕ) [Fact l.Prime],
    (LayerCoordinates.representation (Gal K) (C l)).range ≤ standardFour ℤ_[l])

theorem four_integer_ends (analytic : GeometricUniformisation) (hd : 0 < A.dim)
    (image : (fourRepresentation A C polar).range.index ≠ 0) :
    Nonempty (↥(geometricEndRing A) ≃+* ℤ) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨w,v,hw⟩ := blockForm_pair ℤ_[5] 2 (by decide)
  let j := (standardFour ℤ_[5]).subtype.comp (evalFour 5).toMonoidHom
  refine Elliptic.integer_ends_of_finite_adelic analytic A hd (C 5) (blockForm ℤ_[5] 2)
    (blockForm_alt ℤ_[5] 2) w v hw (fourRepresentation A C polar) image j rfl ?_
  intro e he
  obtain ⟨z,hz⟩ := blockForm_full ℤ_[5] 2 e he
  let g := (blockGL ℤ_[5] 2).symm z.val
  have hg : g ∈ standardFour ℤ_[5] := by
    change blockGL ℤ_[5] 2 g ∈ blockGSp ℤ_[5] 2
    rw [show blockGL ℤ_[5] 2 g = z.val from MulEquiv.apply_symm_apply _ _]
    exact z.property
  refine ⟨(evalFour 5).symm ⟨g,hg⟩,?_⟩
  intro x
  change (evalFour 5 ((evalFour 5).symm ⟨g,hg⟩)).val.val.mulVec x = e x
  rw [MulEquiv.apply_symm_apply]
  exact hz x

theorem fixed_four_periods (analytic : GeometricUniformisation)
    (ref : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → FreeLieReferences p)
    (dim : A.dim = 2) (image : (fourRepresentation A C polar).range.index = 2) :
    Nonempty (↥(geometricEndRing A) ≃+* ℤ) ∧
    ∀ {I : Type} [Fintype I] (q a L : I → ℕ), (∀ i, 2 ≤ q i) →
    ∃ p : I → ℕ, Function.Injective p ∧ (∀ i, selectedPrime (q i) (p i)) ∧
      ∃ bound : ℕ, ∀ r : I → ℕ, (∀ i, bound ≤ r i) → ∃ E : IntermediateField K (AlgebraicClosure K),
        FiniteDimensional K E ∧ ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
        ∀ h : ℕ, Nat.card (torsionOver B.variety (solvableLayer ↥E h)) =
            ∏ i, (p i)^(4*r i*2^h-6*L i+(if h ≡ a i [MOD q i] then L i else 0)) := by
  refine ⟨four_integer_ends A C polar analytic (by omega) (by omega),?_⟩
  intro I _ q a L hq
  exact four_curve A C polar q a L hq image analytic
    (fun p _ hp => surface_from_free_lie (ref p hp))
end Q473Plus.Surface

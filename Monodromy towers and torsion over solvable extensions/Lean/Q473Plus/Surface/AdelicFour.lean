import Q473Plus.Surface.StandardFour
import Q473Plus.Surface.SurfaceActual
import Q473Plus.Surface.OneCurveStandard

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Matrix Filter Topology

local instance standard_four_compact (p : ℕ) [Fact p.Prime] : CompactSpace (standardFour ℤ_[p]) :=
  standard_compact _ (standardFour_dual p)

abbrev fourFactor (l : ℕ) := ∀ h : PLift (Fact l.Prime), letI := h.down; ↥(standardFour ℤ_[l])

def evalFour (l : ℕ) [Fact l.Prime] : fourFactor l ≃* ↥(standardFour ℤ_[l]) where
  toFun f := f ⟨inferInstance⟩
  invFun g _ := g
  left_inv _ := by funext; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (C : ∀ (l : ℕ) [Fact l.Prime], LayerCoordinates l (Fin 4) A.Points)
  (polar : ∀ (l : ℕ) [Fact l.Prime],
    (LayerCoordinates.representation (Gal K) (C l)).range ≤ standardFour ℤ_[l])

noncomputable def fourRepresentation : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ l, fourFactor l where
  toFun σ l _h := letI := _h.down; ⟨LayerCoordinates.representation (Gal K) (C l) σ, polar l ⟨σ,rfl⟩⟩
  map_one' := by
    funext l h
    letI := h.down
    apply Subtype.ext
    exact map_one (LayerCoordinates.representation (Gal K) (C l))
  map_mul' := by
    intro σ τ
    funext l h
    letI := h.down
    apply Subtype.ext
    exact map_mul (LayerCoordinates.representation (Gal K) (C l)) σ τ

theorem four_continuous : Continuous (fourRepresentation A C polar) := by
  refine continuous_pi fun l => continuous_pi fun h => ?_
  letI := h.down
  have ct : Continuous (LayerCoordinates.representation (Gal K) (C l)) :=
    LayerCoordinates.continuous_representation (Gal K) (C l)
      (hgroup := inferInstanceAs (IsTopologicalGroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)))
      (fun x => A.point_stabilizer_isOpen x)
  exact ct.subtype_mk (fun σ => polar l ⟨σ,rfl⟩)

theorem four_place (l : ℕ) [Fact l.Prime] :
    standardPlace A l ((Pi.evalMonoidHom fourFactor l).comp (fourRepresentation A C polar)) :=
  ⟨standardFour ℤ_[l],evalFour l,C l,continuous_apply (⟨inferInstance⟩ : PLift (Fact l.Prime)),standardFour_dual l,rfl⟩

theorem four_curve {I : Type*} [Fintype I] (q a L : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (image : (fourRepresentation A C polar).range.index = 2)
    (analytic : Q473.ModelBridge.GeometricUniformisation)
    (bch : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → SurfaceBCH p) :
    ∃ p : I → ℕ, Function.Injective p ∧ (∀ i, selectedPrime (q i) (p i)) ∧
      ∃ bound : ℕ, ∀ r : I → ℕ, (∀ i, bound ≤ r i) → ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧

        ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)), ∀ h : ℕ,
          Nat.card (torsionOver B.variety (solvableLayer ↥E h)) =
            ∏ i, (p i)^(4*r i*2^h-6*L i+(if h ≡ a i [MOD q i] then L i else 0)) := by
  exact one_curve_standard q a L hq A (fourRepresentation A C polar)
    (four_continuous A C polar) image (fun l _ => four_place A C polar l) analytic bch
end Q473Plus.Surface

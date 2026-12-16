import Q484.Curve.StollArcAnalytic
import Q484.Curve.StollTaylorDerivative
import Q484.Curve.StollPointDerivative
import Q484.Curve.ArcFieldContinuous
namespace Q484.Curve
open Filter Topology CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped Classical CategoryTheory.MonObj
attribute [local instance] sectionAlgebra fieldPointTopology
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {k K : Type} [Field k] [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] [Algebra k K] (C : Over (Spec (.of k)))
    (x : fieldSource k ⟶ C) (B : C.left.Opens) (hB : IsAffineOpen B)
    (y : K → (Over.mk (fieldSpecMap k K) ⟶ C))
    (hy : ∀ z, (y z).left (⊥ : PrimeSpectrum K) ∈ B)
    (h0 : y 0 = fieldPointArrow k K ≫ x)
    (analytic : ∀ a, AnalyticAt K (fun z => sectionValue B a (y z).left (hy z)) 0)
    (A : AbelianVariety k) (f : C ⟶ A.variety) {n : ℕ} (chart : A.parameters (Fin n))

include h0 analytic hB in
theorem stollTranslateCoord (F : C ⟶ A.variety) (hF : x ≫ F = A.origin)
    (eq : ∀ z, y z ≫ F = (y z ≫ f) / (fieldPointArrow k K ≫ x ≫ f)) (i : Fin n) :
    let v : K → A.trivialExtension.ambientPoints K := fun z => Additive.ofMul (y z ≫ f)
    let V := F.left ⁻¹ᵁ chart.U
    let s := F.left.appLE chart.U V le_rfl (chart.coord i)
    ∀ᶠ z in 𝓝 0, ∃ hz : (y z).left (⊥ : PrimeSpectrum K) ∈ V,
      A.trivialExtension.ambientCoord chart (v z - v 0) i = sectionValue V s (y z).left hz := by
  intro v V s
  have hx : (y 0).left (⊥ : PrimeSpectrum K) ∈ V := by
    change (y 0 ≫ F).left (⊥ : PrimeSpectrum K) ∈ chart.U
    rw [h0,Category.assoc,hF]
    change A.origin.left (fieldSpecMap k K (⊥ : PrimeSpectrum K)) ∈ chart.U
    rw [Subsingleton.elim (fieldSpecMap k K (⊥ : PrimeSpectrum K)) (⊥ : PrimeSpectrum k)]
    exact chart.he
  filter_upwards [(arc_field_continuous B hB y hy analytic).eventually
    ((fieldPoint_domain_open (A := C) (L := K) V).mem_nhds hx)] with z hz
  refine ⟨hz,?_⟩
  have e : v z - v 0 = Additive.ofMul (y z ≫ F) := by
    change (y z ≫ f) / (y 0 ≫ f) = y z ≫ F
    rw [h0,Category.assoc,eq]
  rw [e]
  have hm : (y z ≫ F).left (⊥ : PrimeSpectrum K) ∈ chart.U := hz
  unfold VectorExtension.ambientCoord
  split
  · exact (sectionValue_pullLE F.left chart.U V le_rfl (chart.coord i) (y z).left hz).symm
  · rename_i h
    exact (h hm).elim

include hB analytic in
theorem stollTranslatedFirst (good : A.goodParameters chart)
    (ℓ : A.trivialExtension.ambientPoints K →+ (Fin n → K))
    (hℓ : AmbientLogGerm A.trivialExtension chart ℓ) :
    let v : K → A.trivialExtension.ambientPoints K := fun z => Additive.ofMul (y z ≫ f)
    let g := fun z => ℓ (v z - v 0)
    AnalyticAt K g 0 ∧ localIntegralTaylor g 0 = 0 ∧
    ∀ i, localIntegralTaylor g 1 i =
      localIntegralTaylor (fun z => A.trivialExtension.ambientCoord chart (v z - v 0) i) 1 := by
  intro v g
  obtain ⟨hg,hd⟩ := stollArcAnalytic C B hB y hy analytic A f chart good ℓ hℓ
  refine ⟨hg,by simp [localIntegralTaylor_zero,g],fun i => ?_⟩
  have h := (hasDerivAt_pi.mp hd.self_of_nhds i).deriv
  simp only [localIntegralTaylor,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,inv_one,one_smul]
  exact h.symm

end Q484.Curve

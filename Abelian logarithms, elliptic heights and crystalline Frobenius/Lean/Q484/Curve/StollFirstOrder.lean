import Q484.Curve.StollParameterSimple

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Rank Q484.Spread Module MvPolynomial
open scoped Classical CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (C : Over (Spec (.of k)))
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [IsAlgClosed K]

theorem stollFirstOrderAt (A : AbelianVariety k) (f : C ⟶ A.variety) [Mono f.left]
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (L : A.points →+ (Fin n → K)) (bot : stollFixed A Γ L = ⊥)
    (x : fieldSource k ⟶ C) (v : lieSpace C x) (hv : v ≠ 0)
    (c : ℕ → Fin n → K) (h0 : c 0 = 0)
    (w : Fin n → k) (h1 : c 1 = algebraMap k K ∘ w)
    (first : invariantTangent ((lieParameterEquiv A chart good).symm w) =
      (invariantTangent v ≫ f) / (invariantTangent (0 : lieSpace C x) ≫ f)) :
    ExactSeriesOrder (annihilatorIdeal (Submodule.span K (L '' (Γ : Set A.points))) c) 1 := by
  apply annihilator_ideal_order
  rw [annihilator_order_iff]
  constructor
  · intro i hi
    rw [show i = 0 by omega,h0]
    exact Submodule.zero_mem _
  · intro h
    rw [h1] at h
    have hw : w ∈ stollFixed A Γ L := h
    rw [bot] at hw
    have hz : w = 0 := hw
    rw [hz,map_zero,show invariantTangent (0 : lieSpace A.variety A.origin) = 1 from
      Over.OverMorphism.ext (tangentPoint_zero_vector A)] at first
    apply hv
    apply tangentPoint_injective
    apply (cancel_mono f.left).mp
    exact congrArg (fun z : dualFieldSource k ⟶ A.variety => z.left) (div_eq_one.mp first.symm)

variable [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

theorem stollFirstOrder (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (f : C ⟶ A.variety) [IsClosedImmersion f.left]
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (bot : stollFixed A Γ L = ⊥) :
    ∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
      [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
      Dense {z : T | IsAlgebraic ℚ_[q] z} →
      ∀ N : A.points →+ (Fin n → T), A.normalizedLog q chart N →
      commonZeros Γ (stollCurvePoints C A f) L K = commonZeros Γ (stollCurvePoints C A f) N T ∧
      ∀ x ∈ commonZeros Γ (stollCurvePoints C A f) N T,
        ∀ (expand : Lie.localRing C x →ₐ[k] PowerSeries k) (π : Lie.localRing C x),
          expand π = PowerSeries.X → ∀ c : ℕ → Fin n → T, c 0 = 0 →
          ∀ w : Fin n → k, c 1 = algebraMap k T ∘ w →
          invariantTangent ((lieParameterEquiv A chart good).symm w) =
            (invariantTangent (stollParameterTangent C x expand (stollExpansionResidue C x expand)) ≫ f) /
            (invariantTangent (0 : lieSpace C x) ≫ f) →
          ExactSeriesOrder (annihilatorIdeal (Submodule.span T (N '' (Γ : Set A.points))) c) 1 := by
  intro q _ T _ _ _ _ _ _ hT N hN
  obtain ⟨r,g,B,x,_,_,hx,_,spans,all⟩ := stoll_normalized_family main chart good Γ p hd L hn
  obtain ⟨_,heq,y,hy,_,hs⟩ := all q T hT N hN
  refine ⟨heq _ (stollCurvePoints C A f),?_⟩
  have test (d : ℕ) : finrank K (columnsAt (stollMatrix chart B) x) ≤ d ↔
      finrank T (columnsAt (stollMatrix chart B) y) ≤ d := by
    have a := generic_rank_test (stollMatrix chart B) hx d
    have b := generic_rank_test (stollMatrix chart B) hy d
    simp only [Matrix.rank_eq_finrank_span_cols] at a b
    exact a.trans b.symm
  have rankeq := le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)
  have zero : stollFixed A Γ N = ⊥ := by
    apply bot_unique
    intro w h
    rw [← bot]
    change (fun j => algebraMap k K (w j)) ∈ Submodule.span K (L '' (Γ : Set A.points))
    rw [← spans,algebraic_part_test _ hx,rankeq,← algebraic_part_test _ hy,hs]
    exact h
  intro z _ expand π param
  exact stollFirstOrderAt C A f chart good Γ N zero z _
    (stollParameterTangent_ne C z expand (stollExpansionResidue C z expand) π param)

end Q484.Curve

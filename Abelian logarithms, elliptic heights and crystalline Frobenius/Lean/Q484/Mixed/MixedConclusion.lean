import Q484.Mixed.Statement
import Q484.Mixed.MixedDescent
import Q484.Mixed.IndependentDescent
import Q484.Mixed.LogRestrict

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Mixed
set_option maxHeartbeats 1800000

/-- Reduce the geometric assertion to excluding a nonzero rational
polynomial on a single marked number-field model. -/
theorem mixedLogarithm_of_number_field
    (exclude : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
      (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
      [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
      Dense {z : L | IsAlgebraic ℚ_[p] z} →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra F K] [IsAlgClosure F K]
        [Algebra F L] [IsScalarTower F K L], (∃ i : F, i^2 = -1) →
      ∀ (A : AbelianVariety F) (U : VectorExtension A), U.universal →
      (baseChangeExtension K U).universal →
      ∀ (n : ℕ) (c : U.parameters (Fin n)), U.goodParameters c →
      (baseChangeExtension K U).goodParameters (changeChart K c) →
      ∀ l : U.points →+ (Fin n → L), U.normalizedLog p c l →
      ∀ y : U.points, DenseRange (fun m : ℤ => pointSupport A.variety
        (m • U.project (fieldSource F) y).toMul) →
      ∀ (T : Type) [Fintype T] (v : Fˣ), (v : F) = p →
      ∀ b : T → Fˣ, independentModP v b →
      ∀ g : Fˣ →* Multiplicative L, NormalizedLog p (algebraMap F L) g →
      ∀ f : MvPolynomial (Fin n ⊕ T) ℚ, f ≠ 0 →
        MvPolynomial.aeval (Sum.elim (l y) (fun i => (g (b i)).toAdd)) f = 0 → False) :
    allPlacesMixedLogarithm := by
  intro K _ _ _ _ p hp L _ _ _ _ _ _ dense B V hv
  refine ⟨V.project_surjective (L := K) (𝟙 (Spec (.of K))), ?_⟩
  intro n C hg
  obtain ⟨log,hl,_⟩ := V.exists_unique_normalizedLog (L := L) p C hg
  refine ⟨log,hl,?_⟩
  intro x hd T _ u hu a hind f hf
  obtain ⟨F,ff,nf,alg,ac,af,tower,A,U,c,l,y,b,hb,hi,hU,hU',hc,hc',hlog,hdy,hy⟩ :=
    mixed_number_field_log a hv C hg log hl x hd
  let v : Fˣ := Units.mk0 (p : F) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have he : algebraMap F K (v : F) = (u : K) := by
    change algebraMap F K (p : F) = _
    rw [map_natCast,hu]
  have hi' := independent_descent hind v he b hb
  let g := f.comp (Units.map (algebraMap F K).toMonoidHom)
  have hg' : NormalizedLog p (algebraMap F L) g := hf.restrict (F := F)
  have ht : (fun i => (g (b i)).toAdd) = (fun i => (f (a i)).toAdd) := by
    funext i
    have hb' : Units.map (algebraMap F K).toMonoidHom (b i) = a i := Units.ext (hb i)
    change (f (Units.map (algebraMap F K).toMonoidHom (b i))).toAdd = _
    rw [hb']
  rw [← hy, ← ht]
  have h : AlgebraicIndependent ℚ (Sum.elim (l y) (fun i => (g (b i)).toAdd)) :=
    algebraicIndependent_iff.mpr (fun r hr => Classical.byContradiction fun hne =>
      exclude K p L dense F hi A U hU hU' n c hc hc' l hlog y hdy T v rfl b hi' g hg' r hne hr)
  exact h.extendScalars K

end Q484.Mixed

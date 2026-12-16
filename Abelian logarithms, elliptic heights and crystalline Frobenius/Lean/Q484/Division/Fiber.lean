import Q484.Division.Rows
import Q484.Division.Projection
import Q484.Division.Ramification

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Q484.Division
open Q484.Geometry Q484.Readout

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {A : AbelianVariety K} {N : ℕ}

/-- Milne, Abelian Varieties, Prop. 20.7, Cor. 20.8 and Rem. 20.9,
pp. 147–148. Inertia formulation for the marked division fiber alone:
at good places of residue characteristic prime to N, points of this
finite étale fiber rational over L are fixed by inertia. The prime set
is chosen before N. The marking P is the base field point. -/
def milneDivisionInertia [NumberField K] (P : schemePoints A.variety (fieldSource K))
    (S : Finset ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
  ∀ n : ℕ, 0 < n → ∀ q : ℕ, q.Prime → q ∉ S → ¬ q ∣ n →
  ∀ v : Ideal (𝓞 K), v.IsMaximal → v.LiesOver (Ideal.span {(q : ℤ)}) →
  ∀ w : Ideal (𝓞 L), w.IsMaximal → w.LiesOver v →
  ∀ σ : L ≃ₐ[K] L, (∀ x : 𝓞 L, σ • x - x ∈ w) →
  ∀ y : fieldRows A.variety L, n • y = restrictPoints A.variety (fieldPointArrow K L) P →
  σ • y = y

theorem level_tower_base (L : IntermediateField K Ω)
    (E : Over (Spec (.of K))) [GrpObj E] (P : schemePoints E (fieldSource K)) :
    towerPoints K L Ω E (restrictPoints E (fieldPointArrow K L) P) =
      restrictPoints E (fieldPointArrow K Ω) P := by
  have h : towerArrow K L Ω ≫ fieldPointArrow K L = fieldPointArrow K Ω := by
    apply Over.OverMorphism.ext
    exact Over.w (towerArrow K L Ω)
  change Additive.ofMul (towerArrow K L Ω ≫ fieldPointArrow K L ≫ P.toMul) =
    Additive.ofMul (fieldPointArrow K Ω ≫ P.toMul)
  rw [← Category.assoc, h]

theorem level_tower_action [Normal K Ω] (L : IntermediateField K Ω) [Normal K L]
    (E : Over (Spec (.of K))) [GrpObj E] (σ : L ≃ₐ[K] L) (y : fieldRows E L) :
    σ.liftNormal Ω • towerPoints K L Ω E y = towerPoints K L Ω E (σ • y) := by
  have he : (σ.liftNormal Ω).restrictNormal L = σ := by
    apply AlgEquiv.ext
    intro x
    apply (algebraMap L Ω).injective
    rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.liftNormal_commutes]
  rw [← towerPoints_commutes, he]

theorem level_kernel_of_fiber [Normal K Ω] (P : schemePoints A.variety (fieldSource K))
    (Q : fieldRows A.variety Ω) (hQ : N • Q = restrictPoints A.variety (fieldPointArrow K Ω) P)
    (L : IntermediateField K Ω) [Normal K L] (hL : L = levelField N Q)
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ y : fieldRows A.variety L,
      N • y = restrictPoints A.variety (fieldPointArrow K L) P → σ • y = y)
    (hz : ∀ z : L, z ^ N = 1 → σ z = z) :
    ∀ y : L, σ y = y := by
  have fix (Y : fieldRows A.variety Ω) (hY : N • Y = N • Q) : σ.liftNormal Ω • Y = Y := by
    have hh : ∃ y, towerPoints K L Ω A.variety y = Y := by
      subst L
      exact descendFixed _ _ _ fun _ h => divStabilizer_fiber h hY
    obtain ⟨y, hy⟩ := hh
    have hm : N • y = restrictPoints A.variety (fieldPointArrow K L) P := by
      apply towerPoints_injective K L Ω A.variety
      rw [map_nsmul, hy, hY, hQ, level_tower_base]
    rw [← hy, level_tower_action, hσ y hm]
  have hs : σ.liftNormal Ω ∈ divStabilizer K Ω N Q := by
    refine mem_divStabilizer.mpr ⟨?_, fix Q rfl, ?_⟩
    · intro x hx
      have h := fix (x + Q) (by rw [smul_add, hx, zero_add])
      rw [smul_add, fix Q rfl] at h
      exact add_right_cancel h
    · intro z h
      have hm : z ∈ L := hL.symm ▸ roots_in_level N Q z h
      let a : L := ⟨z, hm⟩
      have ha : a ^ N = 1 := by
        apply (algebraMap L Ω).injective
        rw [map_pow, map_one]
        exact h
      change σ.liftNormal Ω (algebraMap L Ω a) = algebraMap L Ω a
      rw [AlgEquiv.liftNormal_commutes, hz a ha]
  intro y
  apply (algebraMap L Ω).injective
  rw [← AlgEquiv.liftNormal_commutes]
  exact (IntermediateField.mem_fixedField_iff (divStabilizer K Ω N Q) (y : Ω)).mp
    (show (y : Ω) ∈ levelField N Q by rw [← hL]; exact y.property) _ hs

end Q484.Division

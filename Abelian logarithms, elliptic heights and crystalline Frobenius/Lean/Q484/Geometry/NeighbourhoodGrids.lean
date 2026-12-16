import Q484.Geometry.CoordinatesLog
import Q484.Geometry.Milne
import Q484.Geometry.Bridge
import Q484.Geometry.OrbitDense

open CategoryTheory AlgebraicGeometry Filter Topology Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra K L]
    [IsScalarTower ℚ K L] {A : AbelianVariety K} (E : VectorExtension A)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ] [IsUltrametricDist (ρ → L)]
attribute [local instance] ambientTopology

theorem independent_of_neighbourhood_grids [IsTopologicalAddGroup (E.ambientPoints L)]
    (C : E.parameters ρ) (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (integral : ∀ m : ℕ, ‖(m : L)‖ ≤ 1) (good : E.goodParameters C)
    (compact : ∀ x : E.points, ∃ B : AddSubgroup (E.ambientPoints L),
      IsCompact (B : Set (E.ambientPoints L)) ∧ restrictPoints E.total (fieldPointArrow K L) x ∈ B)
    (s : (ρ → L) → E.ambientPoints L)
    (hs : ContinuousAt s 0) (hs0 : s 0 = 0)
    (hst : ∀ᶠ x in 𝓝 (0 : E.ambientPoints L), s (E.ambientCoord C x) = x)
    (hts : ∀ᶠ x in 𝓝 (0 : ρ → L), E.ambientCoord C (s x) = x)
    (ha : AnalyticAt L (fun z : (ρ → L) × (ρ → L) => E.ambientCoord C (s z.1 + s z.2)) 0)
    (hi : AnalyticAt L (fun x : ρ → L => E.ambientCoord C (-s x)) 0)
    (milne : A.MilneFiniteFlat)
    (levels : ∀ log : E.points →+ (ρ → L), E.normalizedLog p C log →
      ∃ W ∈ 𝓝 (0 : E.ambientPoints L), ∀ y : E.points,
        restrictPoints E.total (fieldPointArrow K L) y ∈ W →
        DenseRange (fun n : ℤ => pointSupport A.variety
          (n • E.project (fieldSource K) y).toMul) →
        ∃ (τ : ℂ) (M : Matrix ρ ρ ℂ) (b : ρ → ℂ), τ ≠ 0 ∧ HasGridLevels (log y) τ M b) :
    ∃ log : E.points →+ (ρ → L), E.normalizedLog p C log ∧
      ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
        AlgebraicIndependent K (log x) := by
  obtain ⟨log,hn⟩ := E.normalizedLog_of_analytic_coordinates C p hp hc integral good compact
    s hs hs0 hst hts ha hi
  obtain ⟨W,hw,hgrid⟩ := levels log hn
  have ht0 : E.ambientCoord C (0 : E.ambientPoints L) = 0 := by
    simpa only [hs0] using hts.self_of_nhds
  have he : (0 : E.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← map_zero (restrictPoints E.total (fieldPointArrow K L))]
    change (0 : E.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact C.he
  obtain ⟨H,ho,hsu⟩ := open_subgroup_basis_of_analytic_coordinates (E.ambientCoord C) s
    (E.ambientCoord_continuousAt C 0 he) ht0 hs hs0 hst hts ha hi W hw
  let i := restrictPoints E.total (fieldPointArrow K L)
  have cover : ∀ x : E.points, ∃ m : ℕ, 0 < m ∧ m • x ∈ H.comap i := by
    intro x
    obtain ⟨D,hd,hx⟩ := compact x
    let : CompactSpace D := isCompact_iff_compactSpace.mp hd
    obtain ⟨m,hm,hy⟩ := compact_image_positive_multiple D.subtype continuous_subtype_val
      H ho (i x) ⟨⟨i x,hx⟩,rfl⟩
    refine ⟨m,hm,?_⟩
    change i (m • x) ∈ H
    rwa [map_nsmul]
  have surj (m : ℕ) (hm : 0 < m) : Function.Surjective (fun y : A.points => m • y) := by
    obtain ⟨hf,hflat⟩ := milne m hm
    have := A.finite_flat_onto (A.multiplication m).left
    exact A.multiplication_surjective m
  refine ⟨log,hn,fun x hx => ?_⟩
  exact (independent_at_lift E log (H.comap i) cover surj
    (fun y hy h => hgrid y (hsu hy) ((A.cyclicDense_iff_denseRange _).mp h))
    x hx (Function.Embedding.refl ρ)).1

end
end Q484.Geometry.VectorExtension

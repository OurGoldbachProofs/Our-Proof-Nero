import Q484.Geometry.AmbientLog
import Q484.Geometry.ChartBasis

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {ρ : Type} [Fintype ρ]
    (C : E.parameters ρ)
attribute [local instance] ambientTopology

theorem normalizedLog_of_analytic_coordinates_cover [CharZero L] [CompleteSpace L]
    [IsUltrametricDist (ρ → L)] [IsTopologicalAddGroup (E.ambientPoints L)]
    (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (integral : ∀ m : ℕ, ‖(m : L)‖ ≤ 1) (good : E.goodParameters C)
    (cover : ∀ H : AddSubgroup (E.ambientPoints L), IsOpen (H : Set (E.ambientPoints L)) →
      ∀ x : E.points, ∃ n : ℕ, 0 < n ∧ n • restrictPoints E.total (fieldPointArrow K L) x ∈ H)
    (s : (ρ → L) → E.ambientPoints L)
    (hs : ContinuousAt s 0) (hs0 : s 0 = 0)
    (hst : ∀ᶠ x in 𝓝 (0 : E.ambientPoints L), s (E.ambientCoord C x) = x)
    (hts : ∀ᶠ x in 𝓝 (0 : ρ → L), E.ambientCoord C (s x) = x)
    (ha : AnalyticAt L (fun z : (ρ → L) × (ρ → L) => E.ambientCoord C (s z.1 + s z.2)) 0)
    (hi : AnalyticAt L (fun x : ρ → L => E.ambientCoord C (-s x)) 0) :
    ∃ log : E.points →+ (ρ → L), E.normalizedLog p C log := by
  let t : E.ambientPoints L → (ρ → L) := E.ambientCoord C
  let F : (ρ → L) × (ρ → L) → (ρ → L) := fun z => t (s z.1 + s z.2)
  have ht0 : t 0 = 0 := by simpa only [hs0] using hts.self_of_nhds
  have he : (0 : E.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← map_zero (restrictPoints E.total (fieldPointArrow K L))]
    change (0 : E.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact C.he
  have ht := E.ambientCoord_continuousAt C 0 he
  have basis := open_subgroup_basis_of_analytic_coordinates t s ht ht0 hs hs0 hst hts ha hi
  refine E.normalizedLog_of_ambient_law_cover C p hp hc integral good basis cover F ha ?_ ?_ ?_
  · filter_upwards [hts] with x hx
    simpa only [F, hs0, add_zero] using hx
  · filter_upwards [hts] with x hx
    simpa only [F, hs0, zero_add] using hx
  · have h1 : Tendsto Prod.fst (𝓝 (0 : E.ambientPoints L × E.ambientPoints L)) (𝓝 0) :=
      continuous_fst.tendsto _
    have h2 : Tendsto Prod.snd (𝓝 (0 : E.ambientPoints L × E.ambientPoints L)) (𝓝 0) :=
      continuous_snd.tendsto _
    filter_upwards [h1.eventually hst, h2.eventually hst] with z h1' h2'
    exact congrArg t (congrArg₂ (· + ·) h1' h2').symm

end
end Q484.Geometry.VectorExtension

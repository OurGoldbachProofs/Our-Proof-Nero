import Q484.Signed.SigmaLocalGroup
import Q484.Crystal.AffineChart

namespace Q484.Signed
open Filter Topology PowerSeries Q484.Crystal

theorem sigma_affineCoords_ext {K : Type*} [Field K] [DecidableEq K]
    {E : WeierstrassCurve.Affine K} {P Q : E.Point} (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : affineCoords E P false = affineCoords E Q false)
    (hy : affineCoords E P true = affineCoords E Q true) : P = Q := by
  apply affineCoords_inj E hp hq
  funext b
  cases b
  · exact hx
  · exact hy

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] {E : WeierstrassCurve K} {v : PowerSeries K}

noncomputable def SigmaFormalChart.germPoint (d : SigmaFormalChart E v) (z : K) :
    E.toAffine.Point := by
  classical
  exact if z = 0 then 0 else if h : ∃ P, d.atPoint z P then h.choose else 0

@[simp] theorem SigmaFormalChart.germPoint_zero (d : SigmaFormalChart E v) :
    d.germPoint 0 = 0 := by simp [germPoint]

variable (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K] [ell : E.IsElliptic]
include alg ell

theorem SigmaFormalChart.germPoint_eventually (d : SigmaFormalChart E v)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) :
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 → d.atPoint z (d.germPoint z) := by
  obtain ⟨_, A, B, _, hB, hb⟩ := d.bounds p h1 h3
  have ht : ∀ᶠ z : K in 𝓝 0, ‖z‖ * B < 1 :=
    (continuousAt_id.norm.mul continuousAt_const).eventually (gt_mem_nhds (by simp))
  filter_upwards [ht, d.points p h1 h3] with z hz hp
  intro hn
  have hs := sigma_absolute (a := fun i => coeff i v) hB.le hb hz
  obtain ⟨P, hP, _⟩ := hp hn _ ⟨hs.of_norm.hasSum, hs⟩
  have he : ∃ Q, d.atPoint z Q := ⟨P,hP⟩
  rw [germPoint, ite_eq_right hn, dite_eq_left he]
  exact he.choose_spec

theorem SigmaFormalChart.germPoint_cofinite (d : SigmaFormalChart E v)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) :
    Tendsto d.germPoint (𝓝[≠] (0 : K)) cofinite := by
  obtain ⟨s, hs, hi⟩ := d.local_injective p d.germPoint d.germPoint_zero
    (d.germPoint_eventually p h1 h3)
  have avoid (P : E.toAffine.Point) : ∀ᶠ z in 𝓝[≠] (0 : K), d.germPoint z ≠ P := by
    by_cases h : ∃ x ∈ s, d.germPoint x = P
    · obtain ⟨x, hx, rfl⟩ := h
      have hn : ∀ᶠ z in 𝓝[≠] (0 : K), z ≠ x := by
        by_cases he : x = 0
        · subst x
          exact self_mem_nhdsWithin
        exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (show (0 : K) ∈ ({x} : Set K)ᶜ from Ne.symm he))
      filter_upwards [nhdsWithin_le_nhds hs, hn] with z hz hne
      exact fun eq => hne (hi hz hx eq)
    filter_upwards [nhdsWithin_le_nhds hs] with z hz
    exact fun eq => h ⟨z,hz,eq⟩
  intro t ht
  have ha : ∀ᶠ z in 𝓝[≠] (0 : K), ∀ P ∈ tᶜ, d.germPoint z ≠ P :=
    (eventually_all_finite (show (tᶜ).Finite from ht)).mpr (fun P _ => avoid P)
  change ∀ᶠ z in 𝓝[≠] (0 : K), d.germPoint z ∈ t
  filter_upwards [ha] with z hz
  exact Classical.byContradiction fun h => hz _ h rfl

end Q484.Signed



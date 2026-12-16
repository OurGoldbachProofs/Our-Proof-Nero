import Q473Plus.Cad.Tangent

open Filter Topology

namespace Q473Plus.Cad

variable {k A G : Type*} [NontriviallyNormedField k] [NormedRing A]
  [NormedAlgebra k A] [CompleteSpace A] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- Tangents represented by curves, with the derivative taken in the
ambient matrix algebra. -/
def groupTangent (k : Type*) [NontriviallyNormedField k] [NormedAlgebra k A]
    (ρ : G →* Aˣ) (H : Subgroup G) (X : A) : Prop :=
  ∃ f : k → G, f 0 = 1 ∧ ContinuousAt f 0 ∧ (∀ᶠ t in 𝓝 0, f t ∈ H) ∧
    HasDerivAt (fun t => (ρ (f t) : A)) X (0 : k)

theorem tangent_conjugate (ρ : G →* Aˣ) (H : Subgroup G) (a : G)
    (hn : ∀ g ∈ H, a * g * a⁻¹ ∈ H) (Y : A) (hy : groupTangent k ρ H Y) :
    groupTangent k ρ H ((ρ a : A) * Y * (ρ a⁻¹ : A)) := by
  obtain ⟨f, hf, hc, hm, hd⟩ := hy
  refine ⟨fun t => a * f t * a⁻¹, by simp [hf],
    (continuousAt_const.mul hc).mul continuousAt_const, hm.mono fun t ht => hn _ ht, ?_⟩
  simpa only [map_mul, Units.val_mul] using
    ((hd.const_mul (ρ a : A)).mul_const (ρ a⁻¹ : A))

theorem inverse_curve (ρ : G →* Aˣ) (f : k → G) (hf : f 0 = 1) (X : A)
    (hd : HasDerivAt (fun t => (ρ (f t) : A)) X (0 : k)) :
    HasDerivAt (fun t => (↑((ρ (f t))⁻¹ : Aˣ) : A)) (-X) (0 : k) := by
  have hi := (hasFDerivAt_ringInverse (𝕜 := k) (ρ (f 0))).comp_hasDerivAt (0 : k) hd
  simpa [Function.comp_def, hf] using hi

theorem tangent_ideal (ρ : G →* Aˣ) (H U : Subgroup G)
    (hu : IsOpen (U : Set G)) (hn : ∀ a ∈ U, ∀ g ∈ H, a * g * a⁻¹ ∈ H)
    (N : Submodule k A) (hc : IsClosed (N : Set A))
    (he : ∀ Y : A, Y ∈ N ↔ groupTangent k ρ H Y)
    (X Y : A) (hx : groupTangent k ρ ⊤ X) (hy : Y ∈ N) :
    X * Y - Y * X ∈ N := by
  obtain ⟨f, hf, hcont, _, hd⟩ := hx
  let c := fun t => (ρ (f t) : A) * Y * (↑((ρ (f t))⁻¹ : Aˣ) : A)
  have hd' : HasDerivAt c (X * Y - Y * X) (0 : k) := by
    have hh := (hd.mul_const Y).mul (inverse_curve ρ f hf X hd)
    simpa [c, hf, sub_eq_add_neg, Pi.mul_def] using! hh
  have hm : ∀ᶠ t in 𝓝 (0 : k), c t ∈ N := by
    have hu' : ∀ᶠ t in 𝓝 (0 : k), f t ∈ U :=
      hcont (hu.mem_nhds (by rw [hf]; exact U.one_mem))
    filter_upwards [hu'] with t ht
    apply (he _).2
    simpa only [map_inv, c] using tangent_conjugate ρ H (f t) (hn _ ht) Y ((he Y).1 hy)
  apply hc.mem_of_tendsto hd'.tendsto_slope_zero
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
  exact N.smul_mem _ (N.sub_mem (by simpa using ht) hm.self_of_nhds)

end Q473Plus.Cad

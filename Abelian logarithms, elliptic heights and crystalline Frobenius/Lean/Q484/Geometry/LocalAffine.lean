import Q484.Geometry.ContinuousPull

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology

namespace Q484.Geometry
universe u

attribute [local instance] fieldPointTopology

theorem continuous_of_local_affine {K L : Type u} [Field K] [NontriviallyNormedField L]
    [Algebra K L] {A : Over (Spec (.of K))} {X : Type*} [TopologicalSpace X]
    (p : X → (Over.mk (fieldSpecMap K L) ⟶ A))
    (h : ∀ x : X, ∃ (R : CommRingCat.{u}) (f : Spec R ⟶ A.left) (ev : X → R →+* L),
      (∀ a, ContinuousAt (fun z => ev z a) x) ∧
      ∀ᶠ z in 𝓝 x, Spec.map (CommRingCat.ofHom (ev z)) ≫ f = (p z).left) :
    Continuous p := by
  classical
  apply continuous_generateFrom_iff.mpr
  rintro W ⟨U, s, V, hV, rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hval⟩
  obtain ⟨R,f,ev,ha,he⟩ := h x
  let g : X → L := fun z => if hz : (p z).left (⊥ : PrimeSpectrum L) ∈ U
    then sectionValue U s (p z).left hz else 0
  have hg : ∀ᶠ z in 𝓝 x, ∀ hz,
      g z = sectionValue U s (Spec.map (CommRingCat.ofHom (ev z)) ≫ f) hz := by
    filter_upwards [he] with z hz
    rw [hz]
    intro hy
    exact dif_pos hy
  have h0 : (Spec.map (CommRingCat.ofHom (ev x)) ≫ f) (⊥ : PrimeSpectrum L) ∈ U := by
    rw [he.self_of_nhds]
    exact hx
  obtain ⟨hc,hu⟩ := continuousPull f U s ev x ha h0 g hg
  have hmem : g x ∈ V := by
    unfold g
    rw [dif_pos hx]
    exact hval
  filter_upwards [he,hu,hc.eventually (hV.mem_nhds hmem)] with z hz hy hv
  rw [hz] at hy
  unfold g at hv
  rw [dif_pos hy] at hv
  exact ⟨hy,hv⟩

end Q484.Geometry

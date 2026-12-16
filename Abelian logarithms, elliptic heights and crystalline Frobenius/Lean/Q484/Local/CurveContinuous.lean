import Q484.Local.GraphChart
import Q484.Local.AnalyticPull

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Geometry

namespace Q484.Local
attribute [local instance] chartAlgebra fieldPointTopology

universe u
variable {K : Type u} [NontriviallyNormedField K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  {A : Over (Spec (.of K))}

theorem curveContinuousOfSpec {R : Type u} [CommRing R]
    (f : Spec (.of R) ⟶ A.left) (ev : E → R →+* K)
    (ha : ∀ a, AnalyticAt K (fun z => ev z a) 0)
    (a : E → (Over.mk (fieldSpecMap K K) ⟶ A))
    (he : ∀ z, (a z).left = Spec.map (CommRingCat.ofHom (ev z)) ≫ f) :
    ContinuousAt a 0 := by
  unfold ContinuousAt fieldPointTopology
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  rintro W ⟨U, s, V, hV, rfl⟩ ⟨h0, hv⟩
  have aux (z : E) (x : Spec (.of K) ⟶ A.left)
      (hx : x = Spec.map (CommRingCat.ofHom (ev z)) ≫ f) :
      (∃ h : x (⊥ : PrimeSpectrum K) ∈ U, sectionValue U s x h ∈ V) ↔
      ∃ h : PrimeSpectrum.comap (ev z) (⊥ : PrimeSpectrum K) ∈ f ⁻¹ᵁ U,
        sectionValue (f ⁻¹ᵁ U) (f.app U s) (Spec.map (CommRingCat.ofHom (ev z))) h ∈ V := by
    subst x
    rfl
  obtain ⟨hm, hm'⟩ := (aux 0 _ (he 0)).mp ⟨h0, hv⟩
  obtain ⟨x, y, hy, h⟩ := chart_fraction_value (K := K) (f ⁻¹ᵁ U) (f.app U s)
    (PrimeSpectrum.comap (ev 0) (⊥ : PrimeSpectrum K)) hm
  have hy0 : ev 0 y ≠ 0 := hy
  have hv0 : ev 0 x / ev 0 y ∈ V := by rw [← (h (ev 0) hy0).2]; exact hm'
  have ht : ContinuousAt (fun z => ev z x / ev z y) 0 :=
    ((ha x).div (ha y) hy0).continuousAt
  filter_upwards [(ha y).continuousAt.eventually_ne hy0, ht.preimage_mem_nhds (hV.mem_nhds hv0)]
    with z hz hz'
  obtain ⟨hu, hv'⟩ := h (ev z) hz
  exact (aux z _ (he z)).mpr ⟨hu, by rw [hv']; exact hz'⟩

set_option backward.isDefEq.respectTransparency false in
theorem curveContinuous {ρ : Type*} [Fintype ρ] [GrpObj A] {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (hC : IsAffineOpen C.U)
    (a : E → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U})
    (ha : ∀ f, AnalyticAt K (fun z => chartEvaluation C (a z).1 (a z).2 f) 0) :
    ContinuousAt (fun z => fieldPointArrow K K ≫ (a z).val) 0 := by
  apply curveContinuousOfSpec hC.fromSpec
    (fun z => (chartEvaluation C (a z).1 (a z).2).toRingHom) ha
  intro z
  have h := chartSpec_eval C hC (AlgHom.id K _) (chartEvaluation C (a z).1 (a z).2)
    (a z).1 (a z).2 (fun _ => rfl)
  change Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ (a z).val.left = _
  have hi : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := by ext; rfl
  rw [hi, Spec.map_id, Category.id_comp]
  change Spec.map _ ≫ Spec.map (𝟙 _) ≫ _ = _ at h
  rw [Spec.map_id, Category.id_comp] at h
  exact h.symm

end Q484.Local


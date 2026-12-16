import Mathlib

namespace Q484.Curve
open Filter Topology MvPolynomial

theorem tuple_descend (F : Type) [Field F] {L : Type} [NontriviallyNormedField L]
    [Algebra F L] {ι τ : Type} [Fintype ι] [Fintype τ]
    (dense : DenseRange (algebraMap F L)) (x : τ → L) (f : (τ → L) → ι → L)
    (hf : ContinuousAt f x) (R : Finset (MvPolynomial ι F))
    (hR : ∀ r ∈ R, ∀ᶠ z in 𝓝 x, MvPolynomial.aeval (f z) r = 0)
    (h : ∀ᶠ z in 𝓝 x, (∀ i, z i ∈ Set.range (algebraMap F L)) →
      ∀ i, f z i ∈ Set.range (algebraMap F L)) :
    f x ∈ closure (Set.range (fun y : {y : ι → F // ∀ r ∈ R, MvPolynomial.aeval y r = 0} =>
      fun i => algebraMap F L (y.val i))) := by
  have hd : DenseRange (fun z : τ → F => fun i => algebraMap F L (z i)) :=
    DenseRange.piMap (fun _ : τ => dense)
  have hr : ∀ᶠ z in 𝓝 x, ∀ r : ↥R, aeval (f z) r.val = 0 :=
    eventually_all.mpr (fun r => hR r.val r.property)
  apply mem_closure_iff.mpr
  intro U hu hx
  have hU : ∀ᶠ z in 𝓝 x, f z ∈ U := hf.eventually (hu.mem_nhds hx)
  obtain ⟨V,hV,ho,hxV⟩ := mem_nhds_iff.mp (hU.and (hr.and h))
  obtain ⟨w,hw⟩ := hd.exists_mem_open ho ⟨x,hxV⟩
  let z := fun i => algebraMap F L (w i)
  obtain ⟨hz,hrz,hz'⟩ := hV hw
  choose y hy using hz' (fun i => ⟨w i,rfl⟩)
  have he : (fun i => algebraMap F L (y i)) = f z := funext hy
  have rel : ∀ r ∈ R, aeval y r = 0 := by
    intro r hmem
    apply (algebraMap F L).injective
    rw [map_zero]
    change Algebra.ofId F L (aeval y r) = 0
    rw [MvPolynomial.comp_aeval_apply y (Algebra.ofId F L)]
    change aeval (fun i => algebraMap F L (y i)) r = 0
    rw [he]
    exact hrz ⟨r,hmem⟩
  exact ⟨f z,hz,⟨⟨y,rel⟩,he⟩⟩

end Q484.Curve

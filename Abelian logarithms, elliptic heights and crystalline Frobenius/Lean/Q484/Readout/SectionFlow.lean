import Q484.Readout.TranslatedSection

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase
noncomputable section

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (h : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))

def sectionAt (s : Γ(E.total.left, C.U)) (x : fieldRows E.total ℂ) : ℂ :=
  if hx : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U then
    sectionValue C.U s x.toMul.left hx else 0

variable (x : fieldRows E.total ℂ) (hx : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U)
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D i s) y.toMul.left hy)

set_option maxHeartbeats 2200000

include h hx in
theorem sectionAt_analytic (s : Γ(E.total.left, C.U)) :
    AnalyticAt ℂ (fun z => sectionAt C s (x + exp (t.symm z))) 0 := by
  obtain ⟨f,ha,he,_⟩ := translatedSection C x hx s h t
  apply ha.congr
  filter_upwards [he] with z hz
  obtain ⟨hm, hv⟩ := hz
  simp only [sectionAt, dif_pos hm, hv]

include h hx hD in
theorem sectionAt_directional (z : Fin n → ℂ) (s : Γ(E.total.left, C.U)) :
    ∀ᶠ a in 𝓝 (0 : ℂ),
    HasDerivAt (fun u : ℂ => sectionAt C s (x + exp (t.symm (u • z))))
      (∑ i, z i * sectionAt C (D i s) (x + exp (t.symm (a • z)))) a := by
  obtain ⟨_,_,he,_⟩ := translatedSection C x hx s h t
  have ht : Tendsto (fun a : ℂ => a • z) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.smul continuous_const :
      Continuous (fun a : ℂ => a • z)).continuousAt (x := 0) |>.tendsto
  filter_upwards [ht.eventually he] with a ha
  obtain ⟨hm,_⟩ := ha
  let y := x + exp (t.symm (a • z))
  obtain ⟨f,hf,he',hd⟩ := translatedSection C y hm s h t
  have hz : (∑ i, z i • (Pi.single i 1 : Fin n → ℂ)) = z := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  have hd' : fderiv ℂ f 0 z = ∑ i, z i * sectionAt C (D i s) y := by
    conv_lhs => rw [← hz, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hd, hD y hm s i, sectionAt, dif_pos hm, smul_eq_mul]
  have hl : HasDerivAt (fun u : ℂ => (u - a) • z) z a := by
    simpa using ((hasDerivAt_id' a).sub_const a).smul_const z
  have hd'' := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq a hl (by simp)
  rw [hd'] at hd''
  apply hd''.congr_of_eventuallyEq
  have ht' : Tendsto (fun u : ℂ => (u - a) • z) (𝓝 a) (𝓝 0) := by
    simpa using hl.continuousAt.tendsto
  filter_upwards [ht'.eventually he'] with u hu
  obtain ⟨hmem,heq⟩ := hu
  have hy : x + exp (t.symm (u • z)) = y + exp (t.symm ((u - a) • z)) := by
    dsimp [y]
    rw [add_assoc, ← map_add, ← map_add, ← add_smul, add_sub_cancel]
  simp only [Function.comp_apply, hy, sectionAt, dif_pos hmem, heq]

end
end Q484.Readout

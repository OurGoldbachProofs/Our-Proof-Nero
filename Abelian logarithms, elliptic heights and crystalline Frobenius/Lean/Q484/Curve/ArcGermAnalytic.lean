import Mathlib

namespace Q484.Curve
open Filter Topology

variable {F K L : Type} [Field F] [Field K] [Algebra F K]
  [NontriviallyNormedField L]

def arcRegular (φ : K →+* Germ (𝓝 (0 : L)) L) (e : K →+* L) (a : K) : Prop :=
  ∃ f : L → L, φ a = ↑f ∧ AnalyticAt L f 0 ∧ f 0 = e a

theorem arcRegular.add {φ : K →+* Germ (𝓝 (0 : L)) L} {e : K →+* L} {a b : K}
    (ha : arcRegular φ e a) (hb : arcRegular φ e b) : arcRegular φ e (a+b) := by
  obtain ⟨f,hf,af,ef⟩ := ha
  obtain ⟨g,hg,ag,eg⟩ := hb
  refine ⟨f+g,?_,af.add ag,?_⟩
  · rw [map_add,hf,hg,Germ.coe_add]
  · rw [Pi.add_apply,ef,eg,map_add]

theorem arcRegular.mul {φ : K →+* Germ (𝓝 (0 : L)) L} {e : K →+* L} {a b : K}
    (ha : arcRegular φ e a) (hb : arcRegular φ e b) : arcRegular φ e (a*b) := by
  obtain ⟨f,hf,af,ef⟩ := ha
  obtain ⟨g,hg,ag,eg⟩ := hb
  refine ⟨f*g,?_,af.mul ag,?_⟩
  · rw [map_mul,hf,hg,Germ.coe_mul]
  · rw [Pi.mul_apply,ef,eg,map_mul]

theorem arcRegular.inv {φ : K →+* Germ (𝓝 (0 : L)) L} {e : K →+* L} {a : K}
    (ha : arcRegular φ e a) : arcRegular φ e a⁻¹ := by
  by_cases h : a = 0
  · simpa only [h,inv_zero] using ha
  obtain ⟨f,hf,af,ef⟩ := ha
  have hn : f 0 ≠ 0 := by rw [ef]; exact (map_ne_zero_iff e e.injective).mpr h
  refine ⟨fun z => (f z)⁻¹,?_,af.inv hn,by change (f 0)⁻¹ = e a⁻¹; rw [ef,map_inv₀]⟩
  have hm : φ a * (↑(fun z => (f z)⁻¹) : Germ (𝓝 (0 : L)) L) = 1 := by
    rw [hf,← Germ.coe_mul,← Germ.coe_one]
    apply Germ.coe_eq.mpr
    filter_upwards [af.continuousAt.eventually_ne hn] with z hz
    exact mul_inv_cancel₀ hz
  calc
    φ a⁻¹ = φ a⁻¹ * 1 := (mul_one _).symm
    _ = _ := by rw [← hm,← mul_assoc,← map_mul,inv_mul_cancel₀ h,map_one,one_mul]

theorem arc_regular_adjoin (φ : K →+* Germ (𝓝 (0 : L)) L) (e : K →+* L)
    (a : K) (gen : IntermediateField.adjoin F {a} = ⊤)
    (base : ∀ b : F, arcRegular φ e (algebraMap F K b)) (ha : arcRegular φ e a) :
    ∀ z, arcRegular φ e z := by
  intro z
  have hz : z ∈ IntermediateField.adjoin F {a} := by rw [gen]; trivial
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => rwa [Set.mem_singleton_iff.mp hx]
  | algebraMap b => exact base b
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact hx.mul hy
  | inv _ _ hx => exact hx.inv

theorem arc_regular_rational [Algebra F L] (e : K →ₐ[F] L) (t : K)
    (φ : IntermediateField.adjoin F ({t} : Set K) →+* Germ (𝓝 (0 : L)) L)
    (hc : ∀ a : F, φ (algebraMap F _ a) = ↑(fun _ : L => algebraMap F L a))
    (ht : φ ⟨t,IntermediateField.subset_adjoin F _ (Set.mem_singleton t)⟩ =
      ↑(fun z => e t + z)) :
    ∀ z, arcRegular φ (e.toRingHom.comp (algebraMap (IntermediateField.adjoin F {t}) K)) z := by
  let E := IntermediateField.adjoin F ({t} : Set K)

  rintro ⟨z,hz⟩
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨_,ht,analyticAt_const.add analyticAt_id,add_zero _⟩
  | algebraMap b =>
    exact ⟨_,hc b,analyticAt_const,(e.commutes b).symm⟩
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact hx.mul hy
  | inv _ _ hx => exact hx.inv

end Q484.Curve

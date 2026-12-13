import Mathlib
open MeasureTheory Filter
namespace Sym.Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Ω → Ω} {c : ℂ} {f g : Ω → ℂ}

theorem eigen_norm (hT : Ergodic T μ) (hc : ‖c‖ = 1)
    (hf : AEMeasurable f μ) (he : ∀ᵐ x ∂μ, f (T x) = c * f x)
    (hn : ¬ f =ᵐ[μ] (fun _ => 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᵐ x ∂μ, ‖f x‖ = r := by
  obtain ⟨r,hr⟩ := hT.ae_eq_const_of_ae_eq_comp₀ hf.norm.nullMeasurable (by
    filter_upwards [he] with x hx
    simp [Function.comp_apply, hx, norm_mul, hc])
  refine ⟨r,?_,hr⟩
  by_contra! h
  apply hn
  filter_upwards [hr] with x hx
  exact norm_eq_zero.mp (le_antisymm (hx.le.trans h) (norm_nonneg _))

theorem eigen_mult (hT : Ergodic T μ) (hc : ‖c‖ = 1)
    (hf : AEMeasurable f μ) (he : ∀ᵐ x ∂μ, f (T x) = c * f x)
    (hn : ¬ f =ᵐ[μ] (fun _ => 0)) (hg : AEMeasurable g μ)
    (hge : ∀ᵐ x ∂μ, g (T x) = c * g x) :
    ∃ d : ℂ, ∀ᵐ x ∂μ, g x = d * f x := by
  have cn : c ≠ 0 := by intro eq; simp [eq] at hc
  obtain ⟨r,rp,hr⟩ := eigen_norm hT hc hf he hn
  obtain ⟨d,hd⟩ := hT.ae_eq_const_of_ae_eq_comp₀ (hg.div hf).nullMeasurable (by
    filter_upwards [he,hge] with x hx hy
    simp [Function.comp_apply,hx,hy,mul_div_mul_left _ _ cn])
  refine ⟨d,?_⟩
  filter_upwards [hr,hd] with x hx hy
  exact (div_eq_iff (norm_pos_iff.mp (hx.symm ▸ rp : 0 < ‖f x‖))).mp hy

theorem eigen_circle (hT : Ergodic T μ) (hc : ‖c‖ = 1)
    (hf : AEMeasurable f μ) (he : ∀ᵐ x ∂μ, f (T x) = c * f x)
    (hn : ¬ f =ᵐ[μ] (fun _ => 0)) :
    ∃ (a : AddCircle (1:ℝ)) (z : Ω → AddCircle (1:ℝ)) (b : AddCircle (1:ℝ) → ℂ),
    Measurable z ∧ Continuous b ∧ (∀ᵐ x ∂μ, z (T x) = z x + a) ∧
      (∀ᵐ x ∂μ, f x = b (z x)) := by
  classical
  obtain ⟨r,rp,hr⟩ := eigen_norm hT hc hf he hn
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let adjust := fun y : ℂ => if ‖y‖ = 1 then y else (1 : ℂ)
  have adj (y : ℂ) : ‖adjust y‖ = 1 := by unfold adjust; split <;> simp [*]
  let param : ℂ → Circle := fun y => ⟨adjust y, mem_sphere_zero_iff_norm.mpr (adj y)⟩
  have mp : Measurable param := by
    have ma : Measurable adjust := Measurable.ite (measurableSet_eq_fun measurable_id.norm measurable_const) measurable_id measurable_const
    exact ma.subtype_mk
  have co : ∀ y, ‖y‖ = 1 → (param y : ℂ) = y := fun y h => by change adjust y = _; simp [adjust,h]
  let z := fun x => e.symm (param (hf.mk f x / (r : ℂ)))
  have vals : ∀ᵐ x ∂μ, (e (z x) : ℂ) = f x / (r : ℂ) := by
    filter_upwards [hr,hf.ae_eq_mk] with x hx hm
    simp only [z, Homeomorph.apply_symm_apply, ← hm]
    apply co
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos rp, hx, div_self rp.ne']
  refine ⟨e.symm (param c),z,fun u => (e u : ℂ) * r,
    e.symm.continuous.measurable.comp (mp.comp (hf.measurable_mk.div measurable_const)),?_,?_,?_⟩
  · fun_prop
  · filter_upwards [vals,hT.toMeasurePreserving.quasiMeasurePreserving.ae vals,he] with x hx ht eq
    apply e.injective
    have add (u v) : e (u+v) = e u * e v := by
      simp only [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
    rw [add,e.apply_symm_apply (param c)]
    apply Subtype.ext
    change (e (z (T x)) : ℂ) = ((e (z x) * param c : Circle) : ℂ)
    rw [Circle.coe_mul,co c hc,hx,ht,eq]
    ring
  · filter_upwards [vals] with x hx
    rw [hx,div_mul_cancel₀ _ (by exact_mod_cast rp.ne')]
#print axioms eigen_circle
#print axioms eigen_mult
end Sym.Average

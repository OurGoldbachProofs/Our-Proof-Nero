import Q484.Geometry.AffineEval
import Mathlib

namespace Q484.Curve
open Filter Topology
variable {F R K L : Type} [Field F] [CommRing R] [IsDomain R] [Field K]
  [NontriviallyNormedField L] [Algebra F R] [Algebra R K] [IsFractionRing R K]
  [Algebra F L]

private theorem affineRep (R : Type) [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (y : K) :
    ∃ a b : R, b ≠ 0 ∧ algebraMap R K a / algebraMap R K b = y := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R y
  exact ⟨a,b,nonZeroDivisors.ne_zero hb,rfl⟩

noncomputable def affineGermEval (g : L → R →ₐ[F] L) (z : L) (y : K) : L :=
  g z (affineRep R y).choose / g z (affineRep R y).choose_spec.choose

variable (g : L → R →ₐ[F] L) (hg : Function.Injective (g 0))
  (hd : ∀ a, DifferentiableAt L (fun z => g z a) 0)

include hg hd in
theorem affineGermEval_div (a b : R) (hb : b ≠ 0) :
    (fun z => affineGermEval g z (algebraMap R K a / algebraMap R K b)) =ᶠ[𝓝 0]
      fun z => g z a / g z b := by
  let y := algebraMap R K a / algebraMap R K b
  let c := (affineRep R y).choose
  let d := (affineRep R y).choose_spec.choose
  have hd0 : d ≠ 0 := (affineRep R y).choose_spec.choose_spec.1
  have he : algebraMap R K c / algebraMap R K d =
      algebraMap R K a / algebraMap R K b := (affineRep R y).choose_spec.choose_spec.2
  have hi := IsFractionRing.injective R K
  have hcross : c*b = a*d := by
    apply hi
    rw [map_mul, map_mul]
    exact (div_eq_div_iff ((map_ne_zero_iff _ hi).mpr hd0)
      ((map_ne_zero_iff _ hi).mpr hb)).mp he
  have hn (r : R) (hr : r ≠ 0) : ∀ᶠ z in 𝓝 0, g z r ≠ 0 :=
    (hd r).continuousAt.eventually_ne ((map_ne_zero_iff _ hg).mpr hr)
  filter_upwards [hn d hd0, hn b hb] with z hzd hzb
  change g z c / g z d = g z a / g z b
  rw [div_eq_div_iff hzd hzb, ← map_mul, ← map_mul, hcross]

include hg hd in
theorem affineGermEval_regular (a : R) :
    (fun z => affineGermEval g z (algebraMap R K a)) =ᶠ[𝓝 0] fun z => g z a := by
  simpa using affineGermEval_div (K := K) g hg hd a 1 one_ne_zero

include hg hd in
theorem affineGermEval_differentiable (y : K) :
    DifferentiableAt L (fun z => affineGermEval g z y) 0 := by
  obtain ⟨a,b,hb,rfl⟩ := affineRep R y
  exact ((hd a).div (hd b) ((map_ne_zero_iff _ hg).mpr hb)).congr_of_eventuallyEq
    (affineGermEval_div g hg hd a b hb)

private theorem germ_div_add {k : Type} [Field k] (a b c d : k) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a*d+b*c)/(b*d) := by
  field_simp
  <;> ring

include hg hd in
theorem affineGermEval_add (x y : K) :
    (fun z => affineGermEval g z (x + y)) =ᶠ[𝓝 0]
      fun z => affineGermEval g z x + affineGermEval g z y := by
  obtain ⟨a,b,hb,rfl⟩ := affineRep R x
  obtain ⟨c,d,hd',rfl⟩ := affineRep R y
  have hi := IsFractionRing.injective R K
  have he := affineGermEval_div (K := K) g hg hd (a*d+b*c) (b*d) (mul_ne_zero hb hd')
  simp only [map_add, map_mul] at he
  rw [germ_div_add _ _ _ _ ((map_ne_zero_iff _ hi).mpr hb) ((map_ne_zero_iff _ hi).mpr hd')]
  filter_upwards [he, affineGermEval_div (K := K) g hg hd a b hb,
    affineGermEval_div (K := K) g hg hd c d hd',
    (hd b).continuousAt.eventually_ne ((map_ne_zero_iff _ hg).mpr hb),
    (hd d).continuousAt.eventually_ne ((map_ne_zero_iff _ hg).mpr hd')] with z hz h1 h2 h3 h4
  rw [hz,h1,h2,germ_div_add _ _ _ _ h3 h4]

include hg hd in
theorem affineGermEval_mul (x y : K) :
    (fun z => affineGermEval g z (x * y)) =ᶠ[𝓝 0]
      fun z => affineGermEval g z x * affineGermEval g z y := by
  obtain ⟨a,b,hb,rfl⟩ := affineRep R x
  obtain ⟨c,d,hd',rfl⟩ := affineRep R y
  have he := affineGermEval_div (K := K) g hg hd (a*c) (b*d) (mul_ne_zero hb hd')
  simp only [map_mul] at he
  rw [div_mul_div_comm]
  filter_upwards [he, affineGermEval_div (K := K) g hg hd a b hb,
    affineGermEval_div (K := K) g hg hd c d hd'] with z hz h1 h2
  rw [hz,h1,h2,div_mul_div_comm]


theorem affineGermEval_zero [Algebra K L]
    (h0 : ∀ a, g 0 a = algebraMap K L (algebraMap R K a)) (y : K) :
    affineGermEval g 0 y = algebraMap K L y := by
  unfold affineGermEval
  rw [h0,h0,← map_div₀,(affineRep R y).choose_spec.choose_spec.2]

theorem affineGerm_generators (S : Set R) (hs : Algebra.adjoin F S = ⊤)
    (h : ∀ a ∈ S, DifferentiableAt L (fun z => g z a) 0) (a : R) :
    DifferentiableAt L (fun z => g z a) 0 := by
  have hm : a ∈ Algebra.adjoin F S := by rw [hs]; trivial
  induction hm using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap b => simp only [AlgHom.commutes]; exact differentiableAt_const _
  | add a b _ _ ha hb => simp only [map_add]; exact ha.add hb
  | mul a b _ _ ha hb => simp only [map_mul]; exact ha.mul hb

end Q484.Curve

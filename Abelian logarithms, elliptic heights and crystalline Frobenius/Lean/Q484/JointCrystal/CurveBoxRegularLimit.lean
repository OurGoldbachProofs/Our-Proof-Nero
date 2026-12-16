import Mathlib

namespace Q484.JointCrystal
open Filter Topology MvPolynomial
noncomputable section
set_option maxHeartbeats 1800000

variable {K ι : Type*} [NormedField K] {l : Filter ι} {t w : ι → K}

def curveBoxOriginPair (t w : K) : Bool → K := fun j => if j then w else t

theorem curveBoxPolynomialLimit (ht : Tendsto t l (𝓝 0)) (hw : Tendsto w l (𝓝 0))
    (f : MvPolynomial Bool K) :
    Tendsto (fun i => eval (curveBoxOriginPair (t i) (w i)) f) l (𝓝 (eval 0 f)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (tendsto_const_nhds (x := c) (f := l))
  | add f g hf hg => simpa only [map_add] using hf.add hg
  | mul_X f j hf =>
    have hj : Tendsto (fun i => curveBoxOriginPair (t i) (w i) j) l (𝓝 0) := by
      cases j
      · exact ht
      · exact hw
    simpa only [map_mul,eval_X,Pi.zero_apply] using hf.mul hj

theorem curveBoxRegularLimit (ht : Tendsto t l (𝓝 0)) (hw : Tendsto w l (𝓝 0))
    (f g : MvPolynomial Bool K) (hg : eval 0 g ≠ 0) :
    (∀ᶠ i in l, eval (curveBoxOriginPair (t i) (w i)) g ≠ 0) ∧
    Tendsto (fun i => eval (curveBoxOriginPair (t i) (w i)) f /
      eval (curveBoxOriginPair (t i) (w i)) g) l (𝓝 (eval 0 f / eval 0 g)) :=
  ⟨(curveBoxPolynomialLimit ht hw g).eventually (eventually_ne_nhds hg),
    (curveBoxPolynomialLimit ht hw f).div (curveBoxPolynomialLimit ht hw g) hg⟩

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {M : Submonoid R}
    [IsLocalization M S]

def curveBoxOriginValue (φ : R →+* K) (hφ : ∀ b : M, φ b ≠ 0) : S →+* K :=
  IsLocalization.lift (fun b : M => isUnit_iff_ne_zero.mpr (hφ b))

theorem curveBoxLocalizationLimit (ht : Tendsto t l (𝓝 0)) (hw : Tendsto w l (𝓝 0))
    (π : MvPolynomial Bool K →+* R) (hs : Function.Surjective π)
    (φ : R →+* K) (hφ : ∀ b : M, φ b ≠ 0) (h0 : ∀ f, φ (π f) = eval 0 f)
    (ev : ι → R →+* K)
    (he : ∀ᶠ i in l, ∀ f, ev i (π f) = eval (curveBoxOriginPair (t i) (w i)) f)
    (u : S) :
    ∃ f g : MvPolynomial Bool K, π g ∈ M ∧ eval 0 g ≠ 0 ∧
      u * algebraMap R S (π g) = algebraMap R S (π f) ∧
      (∀ᶠ i in l, ev i (π g) ≠ 0) ∧
      Tendsto (fun i => ev i (π f) / ev i (π g)) l (𝓝 (curveBoxOriginValue φ hφ u)) := by
  obtain ⟨⟨a,b⟩,hu⟩ := IsLocalization.surj M u
  change u * algebraMap R S b.val = algebraMap R S a at hu
  obtain ⟨f,hf⟩ := hs a
  obtain ⟨g,hg⟩ := hs b.val
  rw [← hf,← hg] at hu
  have hn : eval 0 g ≠ 0 := by rw [← h0,hg]; exact hφ b
  have hval : curveBoxOriginValue φ hφ u = eval 0 f / eval 0 g := by
    have hh (x : R) : curveBoxOriginValue φ hφ (algebraMap R S x) = φ x :=
      IsLocalization.lift_eq (fun b : M => isUnit_iff_ne_zero.mpr (hφ b)) x
    apply (eq_div_iff hn).mpr
    rw [← h0, ← h0, ← hh, ← hh, ← map_mul, hu]
  obtain ⟨hne,lim⟩ := curveBoxRegularLimit ht hw f g hn
  refine ⟨f,g,hg.symm ▸ b.property,hn,hu,?_,?_⟩
  · filter_upwards [he,hne] with i hi h
    rwa [hi]
  · rw [hval]
    apply lim.congr'
    filter_upwards [he] with i hi
    rw [hi,hi]

end
end Q484.JointCrystal

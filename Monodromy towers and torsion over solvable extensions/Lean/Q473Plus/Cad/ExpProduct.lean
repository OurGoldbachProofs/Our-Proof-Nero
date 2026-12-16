import Q473Plus.Cad.MatrixLog

open Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {k A ι : Type*} [NontriviallyNormedField k] [CharZero k] [NormedRing A]
  [NormedAlgebra k A] [CompleteSpace A] [Fintype ι]

theorem exp_product (hr : 0 < (expSeries k A).radius) (v : ι → A)
    (S : Set A) (hone : (1 : A) ∈ S) (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (hv : ∀ i, ∀ᶠ t in 𝓝 (0 : k), exp (t • v i) ∈ S) (s : Finset ι) :
    ∃ (F : (ι → k) → A) (D : (ι → k) →L[k] A), F 0 = 1 ∧
      (∀ᶠ x in 𝓝 0, F x ∈ S) ∧ HasStrictFDerivAt F D 0 ∧
      ∀ x, D x = ∑ i ∈ s, x i • v i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, 0, rfl, Eventually.of_forall (fun _ => hone),
      hasStrictFDerivAt_const _ _, fun _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨F, D, hF, hm, hd, he⟩ := ih
    let P : (ι → k) →L[k] k := ContinuousLinearMap.proj i
    let B : (ι → k) →L[k] A := P.smulRight (v i)
    have hb : HasStrictFDerivAt (fun x => exp (B x)) B 0 := by
      have h : HasStrictFDerivAt exp (1 : A →L[k] A) (B 0) := by
        simpa using hasStrictFDerivAt_exp_zero_of_radius_pos hr
      exact h.comp 0 B.hasStrictFDerivAt
    refine ⟨(fun x => exp (B x)) * F, B + D, by simp [hF], ?_, ?_, ?_⟩
    · have hp : Tendsto P (𝓝 0) (𝓝 0) := by simpa using P.continuous.tendsto 0
      filter_upwards [hp.eventually (hv i), hm] with x hx hy
      exact hmul _ hx _ hy
    · convert hb.mul' hd using 1
      ext x
      simp [hF, add_comm]
    · intro x
      rw [ContinuousLinearMap.add_apply, he, Finset.sum_insert hi]
      rfl

end Q473Plus.Cad

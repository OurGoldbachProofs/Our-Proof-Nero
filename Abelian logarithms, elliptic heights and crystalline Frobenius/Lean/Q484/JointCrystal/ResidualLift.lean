import Q484.JointCrystal.Arithmetic
import Q484.Criterion.SampleLifts

namespace Q484.JointCrystal
open Q484.Criterion Q484.Spectral NumberField
open scoped NumberField
noncomputable section

variable {F J L : Type} [Field F] [NumberField F] [Fintype J] [Fintype L]

/-- One common coefficient family for all coordinates, with simultaneous
lifts in the full local denominator modules of the actual samples. -/
theorem liftResidual (receiving : Prop) (q : ℕ) (ξ : F)
    (s : Finset (Ideal (𝓞 F))) (R : Ideal (𝓞 F) → Subring F)
    (A : J → F) (T : Ideal (𝓞 F) → L → J → F)
    (hs : ∀ v ∈ s, v.IsMaximal)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)
    (valid : Ideal (𝓞 F) → L → F → Prop)
    (select : ∀ v ∈ s, ∀ i, ∀ a : F, ∃ z, z - a ∈ sampleShift q R (T v i) ∧ valid v i z)
    (hξ : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ s → localMultiple (2 ^ q) (R M : Set F) ξ)
    (hA : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ s → ∀ j, A j ∈ R M)
    (hres : receiving → ∃ c : Ideal (𝓞 F) → L → F,
      ∀ M ∈ s, M.IsMaximal → ∀ j, localMultiple (2 ^ q) (R M : Set F)
        (ξ * (A j - ∑ i, c M i * T M i j))) :
    ∃ lift : Ideal (𝓞 F) → L → F, (∀ v ∈ s, ∀ i, valid v i (lift v i)) ∧
    ∃ r : Residues receiving F J q R,
      r.A = A ∧ r.ξ = ξ ∧ r.s = s ∧
      rawTraceArray r.s r.samples r.ξ r.A r.lift r.T =
        rawTraceArray s (fun _ => Finset.univ) ξ A lift T := by
  classical
  have chosen : ∃ c : Ideal (𝓞 F) → L → F, receiving →
      ∀ M ∈ s, M.IsMaximal → ∀ j, localMultiple (2 ^ q) (R M : Set F)
        (ξ * (A j - ∑ i, c M i * T M i j)) := by
    by_cases h : receiving
    · obtain ⟨c,hc⟩ := hres h
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun e => (h e).elim⟩
  obtain ⟨c,hc⟩ := chosen
  obtain ⟨lift,hzero,hcong,hv⟩ := sample_grid_lifts q ξ s R T hs loc valid select c
  exact ⟨lift, hv, {
    L := L
    s := s
    samples := fun _ => Finset.univ
    ξ := ξ
    A := A
    lift := lift
    T := T
    c := c
    D := fun m v i => sampleDenominator (R m) (T v i)
    hden := fun _ _ _ _ _ _ _ hd => hd
    hzero := fun m hm v hv e i _ => hzero m hm v hv e i
    hcong := fun m hs hm i _ => hcong m hs hm i
    hres := hc
    hξ := hξ
    hA := hA
  }, rfl, rfl, rfl, rfl⟩

end
end Q484.JointCrystal

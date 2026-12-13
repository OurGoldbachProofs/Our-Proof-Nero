import GapsDenInterval
import GapsDenMirror
import GapsFixedMirror
import GapsFixedPower
namespace Gaps.Density
open Gaps.Fixed

theorem intervals {K : ℕ} {R : ℝ} {h e : Fin K → ℕ} (hR : 1 < R)
    (rev : Bool) (dom : Dominates (R+1) e h) :
    ∃ (a b : Fin K → ℝ) (δ : ℝ), (∀ i, 0 < a i) ∧ (∀ i, b i < 1) ∧
    (∀ i, a i < b i) ∧ (∀ i j, i < j → b i < a j) ∧ 0 < δ ∧
    ∀ y : ℕ, 0 < y → ∀ H : Fin K → ℕ,
    (∀ i, a i * y ≤ (H i : ℝ) ∧ (H i : ℝ) ≤ b i * y) →
    StrictMono H ∧ (∀ i j, i < j → δ*y < ((H j - H i : ℕ) : ℝ)) ∧
    (∀ i, (H i : ℝ) < y) ∧
    ∃ U : Fin K → ℕ, Dominates R e U ∧ Mirror rev U H := by
  have m : StrictMono (if rev then mirror h else h) := by
    split
    · exact mirror_mono dom.mono
    · exact dom.mono
  obtain ⟨a,b,δ,ha,hb,hl,sep,pos,applyBox⟩ := perturb hR m
  refine ⟨a,b,δ,ha,hb,hl,sep,pos,?_⟩
  intro y hy H box
  obtain ⟨mono,gap,upper,preserve⟩ := applyBox y hy H box
  refine ⟨mono,gap,upper,?_⟩
  cases rev
  · refine ⟨H,⟨mono,?_⟩,?_⟩
    · intro i j k l x ij kx xl cond
      exact preserve i j k l ij (lt_of_le_of_lt kx xl) (dom.larger i j k l x ij kx xl cond)
    · intro i j ij
      simp [orient]
  · refine ⟨mirror H,⟨mirror_mono mono,?_⟩,?_⟩
    · intro i j k l x ij kx xl cond
      have kl := lt_of_le_of_lt kx xl
      rw [mirror_gap,mirror_gap]
      apply preserve j.rev i.rev l.rev k.rev (by simpa using ij) (by simpa using kl)
      simpa [mirror_gap] using dom.larger i j k l x ij kx xl cond
    · intro i j ij
      simp [orient,mirror_gap]
#print axioms intervals
end Gaps.Density

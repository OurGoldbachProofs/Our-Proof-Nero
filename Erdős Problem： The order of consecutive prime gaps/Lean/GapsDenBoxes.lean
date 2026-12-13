import GapsDenIntervals
import GapsDenShifts
import GapsDenPattern
import GapsFixedLayout
open Finset Filter
namespace Gaps.Density
open Gaps.Fixed

theorem boxes {K : ℕ} (hK : 0 < K) {R : ℝ} (hR : 1 < R)
    (rev : Bool) {e : Fin K → ℕ} (he : Function.Injective e) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ᶠ y : ℕ in atTop, ∃ S : Finset (Finset ℕ),
      c * (y:ℝ)^K ≤ S.card ∧ ∀ H ∈ S, H ∈ (range (y+1)).powersetCard K ∧
        ∃ h : Fin K → ℕ, StrictMono h ∧ H = univ.image h ∧
          (∀ i, K.factorial ∣ h i) ∧
          (∀ i j, i < j → δ*y < ((h j - h i : ℕ) : ℝ)) ∧
          (∀ i, (h i : ℝ) < y) ∧
          ∃ U : Fin K → ℕ, Dominates R e U ∧ Mirror rev U h := by
  obtain ⟨A,hA⟩ := exists_nat_gt (R+1+1)
  obtain ⟨a,b,δ,ha,hb,hl,hs,hd,app⟩ := intervals hR rev
    (shifts_dominate (show 1 < R+1 by linarith) hA (show 0 < (1:ℕ) by decide) he)
  obtain ⟨c,hc,ev⟩ := Gaps.Density.shifts hK a b ha hb hl hs
  refine ⟨c,δ,hc,hd,?_⟩
  filter_upwards [ev,eventually_gt_atTop 0] with y hy pos
  obtain ⟨S,card,good⟩ := hy
  refine ⟨S,card,?_⟩
  intro H mem
  obtain ⟨sub,h,mono,eq,bound⟩ := good H mem
  exact ⟨sub,h,mono,eq,fun i => (bound i).1,(app y pos h (fun i => (bound i).2)).2⟩
#print axioms boxes
end Gaps.Density

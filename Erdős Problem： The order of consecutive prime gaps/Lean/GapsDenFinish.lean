import GapsDenWeighted
import GapsDenBridge
import GapsOverlap
open Finset Filter
open scoped Classical
namespace Gaps.Density

theorem of_rough {m K : ℕ} {c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (rough : RoughMoments m K c) : Estimates m K := by
  obtain ⟨a,ha,ev⟩ := rough
  obtain ⟨C,hC,ov⟩ := Overlap.estimates K hK 1 c one_pos hc
  obtain ⟨D,hD,mean⟩ := mean_add (2*K)
  refine ⟨a,C,D,ha,hC,hD,?_⟩
  filter_upwards [ev,ov,eventually_gt_atTop 1] with N mom hov hN
  obtain ⟨z,hz,_,log,est⟩ := hov
  intro y yp hy
  obtain ⟨w,prob,bound⟩ := weighted ha hN hz log hy mom
  have primes : ∀ p ∈ (z+1).primesBelow, Nat.Prime p := fun p hp => (Nat.mem_primesBelow.mp hp).2
  have pair H (el : Eligible K y H) T (et : Eligible K y T) :=
    est w H T (mem_powersetCard.mp el.1).2 (mem_powersetCard.mp et.1).2 (bound H el) (bound T et)
  exact ⟨fun U => singular (z+1).primesBelow U + 1,w,
    fun U => add_nonneg (singular_nonneg _ _ primes) zero_le_one,
    mean _ primes y yp,prob,fun H el T et => (pair H el T et).1,
    fun H el t ht => (pair H el H el).2 t (mem_sdiff.mp ht).2⟩

theorem finish {B m : ℕ} {c R α : ℝ} (hB : 0 < B) (hm : 400*3 ≤ m) (hc : 0 < c)
    (rough : RoughMoments m (100*B) c) (hR : 1 < R) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ π : Equiv.Perm (Fin 3),
      δ * N / Real.log N ≤ (((Ioc N (2*N)).filter (Good R π (δ * Real.log N) (α * Real.log N))).card : ℝ) :=
  density hB ((of_rough (by positivity) hc rough).events hm (by positivity)) hR hα
#print axioms finish
end Gaps.Density

import GapsFixedWindow
import GapsFixedShifts
import GapsFixedCount
import GapsSteps

namespace Gaps
open Filter
open Gaps.Fixed

/-- Select a recurrent prime gap vector with the prescribed location and
orientation of its peak. The sieve input is restricted to fixed shifts. -/
theorem peak_of_moments {k m B : ℕ} {R : ℝ} (hk : 0 < k) (hR : 1 < R)
    (hm : 400*k ≤ m) (hB : 0 < B) (sieve : FixedMoments m (100*B))
    (rev dec : Bool) (p : Fin k) :
    ∃ π : Equiv.Perm (Fin k), FixedSep R π ∧ Pattern rev dec p π := by
  obtain ⟨U,H,e,dom,mir,lay,mono,div⟩ := fixed_shifts (K := 100*B) hB hR rev dec
  have often : ∀ᶠ N : ℕ in atTop,
      ∃ n ∈ Finset.Ioc N (2*N), Clean H n ∧ TwoBlocks k (blocks B rev) (selected H n) := by
    filter_upwards [sieve H mono (admissible_of_dvd div)] with N event
    obtain ⟨w,mom,clean⟩ := event
    obtain ⟨n,hn,pos,two⟩ := mom.blocks_exists hk hm (by omega) (blocks B rev)
      (blocks_size rfl hB rev) (blocks_part rfl hB rev)
    exact ⟨n,hn,clean n hn pos,two⟩
  obtain ⟨S,two,repeatS⟩ := fixed_to_recurs (P := TwoBlocks k (blocks B rev)) mono often
  obtain ⟨I,π,inc,mem,step,order,sep,pat⟩ := window hR dom mir lay two p
  refine ⟨π,⟨_,order,sep,?_⟩,pat⟩
  intro M
  obtain ⟨n,hn,clean,sel⟩ := repeatS M
  rw [← sel] at mem step
  exact ⟨n + H (I 0),hn.trans (Nat.le_add_right _ _),realizes_of_step mono clean inc mem step⟩

/-- Theorem 3.2, with the fixed-shift sieve displayed explicitly. -/
theorem fixed_of_moments {k m B : ℕ} {R : ℝ} (hk : 3 ≤ k) (hR : 1 < R)
    (hm : 400*k ≤ m) (hB : 0 < B) (sieve : FixedMoments m (100*B)) :
    4*k-6 ≤ Nat.card {π : Equiv.Perm (Fin k) // FixedSep R π} := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply Gaps.Fixed.count hk
  intro rev dec p _
  obtain ⟨π,fixed,pat⟩ := peak_of_moments (k := k) (by omega) hR hm hB sieve rev dec p
  exact ⟨π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fixed⟩,pat⟩

#print axioms peak_of_moments
#print axioms fixed_of_moments
end Gaps

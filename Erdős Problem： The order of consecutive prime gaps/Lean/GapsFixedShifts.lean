import GapsFixedPower
import GapsFixedMirror
import GapsFixedLayout
namespace Gaps.Fixed
open Finset

theorem fixed_shifts {K B : ℕ} (hB : 0 < B) {R : ℝ} (hR : 1 < R) (rev dec : Bool) :
    ∃ U H e : Fin K → ℕ, Dominates R e U ∧ Mirror rev U H ∧ Layout B dec e ∧
      StrictMono H ∧ (∀ p : ℕ, p.Prime → p ≤ K → ∀ i, p ∣ H i) := by
  obtain ⟨A,hA⟩ := exists_nat_gt (R+1)
  obtain ⟨e,he⟩ := exists_layout K B hB dec
  let U := shifts A K.factorial e
  have dom : Dominates R e U := shifts_dominate hR hA (Nat.factorial_pos _) he.inj
  have dvd (p : ℕ) (hp : p.Prime) (le : p ≤ K) (i : Fin K) : p ∣ U i :=
    dvd_trans (Nat.dvd_factorial hp.pos le) (shifts_dvd i)
  cases rev with
  | false => exact ⟨U,U,e,dom,fun _ _ _ => rfl,he,dom.mono,dvd⟩
  | true =>
    refine ⟨U,fun i => univ.sup U - U i.rev,e,dom,?_,he,?_,?_⟩
    · intro i j _
      simp [orient]
      have := le_sup (f := U) (mem_univ j)
      omega
    · intro i j ij
      have s := dom.mono (show j.rev < i.rev by simpa using ij)
      have := le_sup (f := U) (mem_univ i.rev)
      change univ.sup U - U i.rev < univ.sup U - U j.rev
      omega
    · intro p hp le i
      obtain ⟨j,_,hj⟩ := exists_mem_eq_sup univ (show (univ : Finset (Fin K)).Nonempty from
        ⟨i,mem_univ i⟩) U
      apply Nat.dvd_sub _ (dvd p hp le i.rev)
      rw [hj]
      exact dvd p hp le j
#print axioms fixed_shifts
end Gaps.Fixed

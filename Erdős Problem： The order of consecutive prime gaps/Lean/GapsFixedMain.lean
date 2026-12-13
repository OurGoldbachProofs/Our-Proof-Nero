import GapsFixed
import GapsParameters
import GapsDenPattern
namespace Gaps
open Filter
variable (sieve : ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, 216 ∣ K →
    192*(m:ℝ) ≤ Real.log K → Real.log K ≤ 192*m+1 → FixedMoments m K)

include sieve in
theorem fixed_of_sieve {k : ℕ} {R : ℝ} (hk : 3 ≤ k) (hR : 1 < R) :
    4*k-6 ≤ Nat.card {π : Equiv.Perm (Fin k) // FixedSep R π} := by
  obtain ⟨m,B,hm,hB,mom⟩ := fixed_parameters k sieve
  exact fixed_of_moments hk hR hm hB mom

include sieve in
theorem three_fixed_of_sieve {R : ℝ} (hR : 1 < R) (π : Equiv.Perm (Fin 3)) :
    FixedSep R π := by
  obtain ⟨rev,dec,p,_,force⟩ := Density.forced_pattern π (Gaps.Fixed.count (by decide))
  obtain ⟨m,B,hm,hB,mom⟩ := fixed_parameters 3 sieve
  obtain ⟨σ,fixed,pat⟩ := peak_of_moments (by decide) hR hm hB mom rev dec p
  exact (force σ pat) ▸ fixed

include sieve in
theorem Ffix_linear_of_sieve {k : ℕ} (hk : 3 ≤ k) : 4*k-6 ≤ Ffix k := by
  apply (fixed_of_sieve sieve hk (show (1:ℝ) < 2 by norm_num)).trans
  exact Nat.card_le_card_of_injective
    (fun π : {π : Equiv.Perm (Fin k) // FixedSep 2 π} =>
      (⟨π.val,by obtain ⟨d,ord,_,recurs⟩ := π.property; exact ⟨d,ord,recurs⟩⟩ :
        {π : Equiv.Perm (Fin k) // Fixed k π}))
    (fun _ _ e => Subtype.ext (congrArg (fun z : {π : Equiv.Perm (Fin k) // Fixed k π} => z.val) e))

#print axioms fixed_of_sieve
#print axioms three_fixed_of_sieve
#print axioms Ffix_linear_of_sieve
end Gaps

import GapsSieveBase
open Finset
namespace Gaps.Sieve
def insertP {K : ℕ} (p : ℕ) (r : Fin K → ℕ) (S : Finset (Fin K)) (i : Fin K) := if i ∈ S then p * r i else r i
end Gaps.Sieve

import GapsSieveWLower
import GapsSieveWBase
import GapsSieveWExtend
import GapsSieveWPrime
import GapsSieveWProd
open Finset
namespace Gaps.Sieve

theorem allowed_count (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ W : ℕ, 0 < W → ∀ H : Fin K → ℕ, StrictMono H → Admissible H →
      c * W * ((W.totient:ℝ)/W)^K ≤ (((Finset.range W).filter (fun b => ∀ i, Nat.Coprime (b+H i) W)).card : ℝ) :=
  allowed_of_prod K (fun hw H => allowed_prod hw H) (fun hp H => allowed_prime hp H) (fun {_} hp {_} ha => adm_lt hp ha)
#print axioms allowed_count
end Gaps.Sieve

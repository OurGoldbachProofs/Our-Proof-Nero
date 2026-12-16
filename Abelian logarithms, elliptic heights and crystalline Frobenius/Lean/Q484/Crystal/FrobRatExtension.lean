import Q484.Crystal.FrobRatDegree
import Q484.Crystal.FrobFinrank

namespace Q484.Crystal

theorem frob_rat_extension_finrank (k L : Type*) [Field k] [Field L]
    [Algebra (RatFunc k) L] [Module.Finite (RatFunc k) L]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP L p] :
    Module.finrank (frobenius L p).fieldRange L = p :=
  frob_finrank (RatFunc k) L p (frob_rat_finrank k p)

end Q484.Crystal

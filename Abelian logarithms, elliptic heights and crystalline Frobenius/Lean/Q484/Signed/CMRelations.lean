import Q484.Signed.CMDefect
import Q484.Signed.CMHeight
import Q484.Signed.CMIdeal

namespace Q484.Signed
open MvPolynomial
universe u

variable {ι F : Type*} {K L : Type u} [Finite ι] [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

/- Lines 3910–3933. A single extra transcendental parameter can
produce at most one irreducible equation up to association. -/
theorem cm_relations_associated {x : ι → L} (hx : AlgebraicIndependent F x)
    (hk : Algebra.trdeg F K ≤ 1) {p q : MvPolynomial ι K}
    (hp : Irreducible p) (hq : Irreducible q)
    (hpx : aeval x p = 0) (hqx : aeval x q = 0) : Associated p q := by
  classical
  have ht := cmHeight x (cmDefect hx hk)
  haveI : (RingHom.ker (aeval x : MvPolynomial ι K →ₐ[K] L)).IsPrime := RingHom.ker_isPrime _
  exact cmIdeal_associated ht hp hq (RingHom.mem_ker.mpr hpx) (RingHom.mem_ker.mpr hqx)

theorem cm_relations_exclusion {x : ι → L} (hx : AlgebraicIndependent F x)
    (hk : Algebra.trdeg F K ≤ 1) {p q : MvPolynomial ι K}
    (hp : Irreducible p) (hq : Irreducible q)
    (hpx : aeval x p = 0) (hqx : aeval x q = 0)
    (y : ι → K) (hpy : aeval y p = 0) (hqy : aeval y q ≠ 0) : False :=
  cmIdeal_specialization_ne (aeval y).toRingHom hpy hqy
    (cm_relations_associated hx hk hp hq hpx hqx)

end Q484.Signed


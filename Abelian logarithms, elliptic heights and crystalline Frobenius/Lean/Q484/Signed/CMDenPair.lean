import Q484.Signed.CMDenReduced
import Q484.Signed.CMPointDenNorm
import Q484.Signed.SigmaDenGlobal
import Q484.Signed.SigmaDenLocal

namespace Q484.Signed
open Q484.Height Polynomial

local instance denPairPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

theorem cm_den_pair (A B U V : ℚ[X]) (ha : A.Monic) (hb : B.degree < A.degree)
    (bez : U*A + V*B = 1) :
    ∃ ε : Nat.Primes → ℚ, (∀ q, 0 < ε q) ∧
    ∀ (W W' : WeierstrassCurve.Affine ℤ)
      (P : (W.map (Int.castRingHom ℚ)).Point) (Q : (W'.map (Int.castRingHom ℚ)).Point),
      let x := bernardiX P
      let d := Nat.sqrt x.den
      let R := B.eval x
      R ≠ 0 → bernardiX Q = A.eval x / R →
      (∀ q : Nat.Primes, (cmIntegralAt q.val A ∧ cmIntegralAt q.val B ∧
        cmIntegralAt q.val U ∧ cmIntegralAt q.val V) ∨ padicNorm q.val (d : ℚ) < ε q) →
      (Nat.sqrt (bernardiX Q).den : ℚ)^2 = |R| * (d : ℚ)^(2*A.natDegree) := by
  choose ε hε reduced using fun q : Nat.Primes => cm_den_reduced q.val A B U V ha hb bez
  refine ⟨ε,hε,?_⟩
  intro W W' P Q x d R hr hx small
  have nz (Y : WeierstrassCurve.Affine ℤ)
      (T : (Y.map (Int.castRingHom ℚ)).Point) : Nat.sqrt (bernardiX T).den ≠ 0 := by
    intro h
    apply (bernardiX T).den_ne_zero
    rw [cm_point_den_square Y T,h]
    norm_num
  have hd : d ≠ 0 := nz W P
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  apply sigma_den_global d _ A.natDegree R hd (nz W' Q)
  intro q
  refine sigma_den_quotient q ((d : ℚ)^(2*A.natDegree) * A.eval x) R (bernardiX Q)
    A.natDegree d _ hr hd ?_ ?_ (cm_point_den_padic W' Q q)
  · rw [hx,mul_div_mul_left _ _ (pow_ne_zero _ hd')]
  · have eq := cm_point_den_padic W P q
    change max 1 ‖(x : ℚ_[q.val])‖ * ‖(d : ℚ_[q.val])‖ ^ 2 = 1 at eq
    rw [← show ((d : ℚ) : ℚ_[q.val]) = (d : ℚ_[q.val]) from Rat.cast_natCast d] at eq
    simp only [Padic.eq_padicNorm] at eq
    have eq' : max 1 (padicNorm q.val x) * padicNorm q.val (d : ℚ)^2 = 1 := by
      exact_mod_cast eq
    have h := reduced q x d hd' eq' (small q)
    have cast : max ‖(((d : ℚ)^(2*A.natDegree)*A.eval x : ℚ) : ℚ_[q.val])‖
        ‖(((d : ℚ)^(2*A.natDegree)*B.eval x : ℚ) : ℚ_[q.val])‖ = 1 := by
      simp only [Padic.eq_padicNorm]
      exact_mod_cast h
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,R] using cast

end Q484.Signed


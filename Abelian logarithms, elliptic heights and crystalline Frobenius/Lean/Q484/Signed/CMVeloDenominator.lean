import Q484.Signed.RationalVeloImage
import Q484.Signed.CMDenUniform
import Q484.Signed.CMVeloAvoid

namespace Q484.Signed
open Q484.Height Polynomial
open scoped Classical
local instance cmVeloPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

variable (W V : WeierstrassCurve.Affine ℤ)
  [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
  [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
  [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
  (origin : ∀ q : Nat.Primes, BernardiOrigin W q.val)

include origin in
set_option maxHeartbeats 1500000 in
theorem cm_velo_denominator {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {E E' : WeierstrassCurve.Affine K} (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    (f₀ : (W.map (Int.castRingHom ℚ)).Point →+ (V.map (Int.castRingHom ℚ)).Point)
    (f : E.Point →+ E'.Point) [Fintype f.ker]
    (i : (W.map (Int.castRingHom ℚ)).Point → E.Point)
    (j : (V.map (Int.castRingHom ℚ)).Point → E'.Point)
    (hi : Function.Injective i)
    (xi : ∀ A, sigmaPointX (i A) = (bernardiX A : K))
    (xj : ∀ A, sigmaPointX (j A) = (bernardiX A : K))
    (comm : ∀ A, f (i A) = j (f₀ A))
    (c l : K) (hl : l ≠ 0) (ev : ∀ A : E.Point, f A ≠ 0 →
      (veloA f.ker c).eval (sigmaPointX A) / (veloB f.ker l).eval (sigmaPointX A) =
        sigmaPointX (f A)) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ P : (W.map (Int.castRingHom ℚ)).Point,
      (∀ k : ℕ, 0 < k → k • P ≠ 0) → 0 < m → f (i (m • P)) ≠ 0 →
      ∃ R : ℚ, (R : K) = l^2 * ∏ T ∈ (Finset.univ : Finset f.ker).erase 0,
        ((bernardiX (m • P) : K)-sigmaPointX (T : E.Point)) ∧
      (Nat.sqrt (bernardiX (f₀ (m • P))).den : ℚ)^2 =
        |R| * (Nat.sqrt (bernardiX (m • P)).den : ℚ)^(2*Fintype.card f.ker) := by
  by_cases ht : ∃ P : (W.map (Int.castRingHom ℚ)).Point, ∀ k : ℕ, 0 < k → k • P ≠ 0
  · obtain ⟨P,hP⟩ := ht
    have inf := velo_rational_image f₀ f i j hi xi xj comm P hP c l ev
    obtain ⟨A,B,ha,cop,deg,ltB,nb,ma,mb,prod⟩ := velo_rational f.ker h1 h3 c l hl inf
    have hdeg : B.degree < A.degree := by
      rw [degree_eq_natDegree nb,degree_eq_natDegree ha.ne_zero]
      exact_mod_cast ltB
    obtain ⟨n,hn,den⟩ := cm_den_uniform W origin A B ha hdeg cop
    refine ⟨n,hn,?_⟩
    intro m hm Q hQ pos nz
    let x := bernardiX (m • Q)
    refine ⟨B.eval x,prod x,?_⟩
    have hx : B.eval x ≠ 0 := by
      intro ez
      have non : ((B.eval x : ℚ) : K) ≠ 0 := by
        rw [prod]
        refine mul_ne_zero (pow_ne_zero _ hl) (Finset.prod_ne_zero_iff.mpr ?_)
        intro T hT
        exact sub_ne_zero.mpr ((xi (m • Q)) ▸ cm_velo_avoid f (i (m • Q)) nz T
          (Finset.mem_erase.mp hT).1)
      exact non (by rw [ez,Rat.cast_zero])
    rw [← deg]
    refine den m hm Q (hQ m pos) V (f₀ (m • Q)) hx ?_
    have eq := ev _ nz
    rw [xi,comm,xj,← ma,← mb] at eq
    have cast (A : ℚ[X]) : (A.map (algebraMap ℚ K)).eval (x : K) = ((A.eval x : ℚ) : K) := by
      have e : (A.map (algebraMap ℚ K)).eval (algebraMap ℚ K x) = algebraMap ℚ K (A.eval x) := by rw [eval_map_apply]
      simpa using e
    apply (Rat.cast_injective (α := K))
    rw [Rat.cast_div]
    rw [cast A,cast B] at eq
    exact eq.symm
  · exact ⟨1,one_pos,fun _ _ P hp => (ht ⟨P,hp⟩).elim⟩
end Q484.Signed

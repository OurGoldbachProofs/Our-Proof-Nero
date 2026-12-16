import Q484.Signed.CMDenFiniteBad
import Q484.Signed.CMDenPair
import Q484.Signed.CMPointDenSmall

namespace Q484.Signed
open Q484.Height Polynomial Filter
open scoped Classical
local instance cmUniformPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

variable (W : WeierstrassCurve.Affine ℤ)
  [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
  [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
  [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
  (origin : ∀ q : Nat.Primes, BernardiOrigin W q.val)

include origin in
theorem cm_den_uniform (A B : ℚ[X]) (ha : A.Monic) (hb : B.degree < A.degree)
    (cop : IsCoprime A B) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ P : (W.map (Int.castRingHom ℚ)).Point,
      m • P ≠ 0 → ∀ (W' : WeierstrassCurve.Affine ℤ)
      (Q : (W'.map (Int.castRingHom ℚ)).Point),
      let x := bernardiX (m • P)
      let d := Nat.sqrt x.den
      let R := B.eval x
      R ≠ 0 → bernardiX Q = A.eval x / R →
      (Nat.sqrt (bernardiX Q).den : ℚ)^2 = |R| * (d : ℚ)^(2*A.natDegree) := by
  classical
  obtain ⟨U,V,bez⟩ := cop
  obtain ⟨ε,hε,pair⟩ := cm_den_pair A B U V ha hb bez
  have hF := cm_den_finite_bad A B U V
  let bad := {q : Nat.Primes | ¬(cmIntegralAt q.val A ∧ cmIntegralAt q.val B ∧
    cmIntegralAt q.val U ∧ cmIntegralAt q.val V)}
  have fin : bad.Finite := hF
  obtain ⟨n,hn,shrink⟩ := cm_point_den_small W origin fin.toFinset ε (fun q _ => hε q)
  refine ⟨n,hn,?_⟩
  intro m hm P hP W' Q x d R hr eq
  refine pair W W' (m • P) Q hr eq ?_
  intro q
  by_cases h : q ∈ bad
  · exact .inr (shrink m hm P hP q (fin.mem_toFinset.mpr h))
  · exact .inl (not_not.mp h)

end Q484.Signed

import Q484.Curve.TranscendentalSupport

namespace Q484.Curve
open Polynomial Filter Topology Cardinal
variable {F R L : Type} [Field F] [CommRing R] [IsDomain R] [NontriviallyNormedField L]
  [Algebra F R] [Algebra F L]

theorem simple_affine_relation [CharZero R] (S : Subalgebra F R) (a : R)
    (ha : IsAlgebraic S a) :
    ∃ P : Polynomial S, aeval a P = 0 ∧ aeval a (derivative P) ≠ 0 := by
  classical
  have ex : ∃ n : ℕ, ∃ P : Polynomial S, P ≠ 0 ∧ aeval a P = 0 ∧ P.natDegree = n := by
    obtain ⟨P,hP,h⟩ := ha
    exact ⟨_,P,hP,h,rfl⟩
  obtain ⟨P,hP,h,hdeg⟩ := Nat.find_spec ex
  refine ⟨P,h,?_⟩
  have hd : derivative P ≠ 0 := by
    intro hd
    have he := eq_C_of_derivative_eq_zero hd
    rw [he, aeval_C] at h
    have hz : P.coeff 0 = 0 := by
      apply Subtype.ext
      exact h
    exact hP (by rw [he,hz,map_zero])
  intro hzero
  have hlt := degree_derivative_lt hP
  rw [degree_eq_natDegree hd, degree_eq_natDegree hP, hdeg] at hlt
  exact Nat.find_min ex (WithBot.coe_lt_coe.mp hlt) ⟨_,hd,hzero,rfl⟩

theorem affine_secant {T : Type*} {l : Filter T} (S : Subalgebra F R)
    (a : R) (x y : T → R →ₐ[F] L) (e : R →ₐ[F] L)
    (hx : ∀ b, Tendsto (fun z => x z b) l (𝓝 (e b)))
    (hy : ∀ b, Tendsto (fun z => y z b) l (𝓝 (e b))) (P : Polynomial S) :
    ∃ q : T → L, Tendsto q l (𝓝 (e (aeval a (derivative P)))) ∧
      ∀ z, (∀ b : S, x z b = y z b) →
        x z (aeval a P) - y z (aeval a P) = (x z a - y z a) * q z := by
  induction P using Polynomial.induction_on with
  | C b =>
    refine ⟨fun _ => 0, by simpa using (tendsto_const_nhds (x := (0 : L)) (f := l)), ?_⟩
    intro z he
    rw [aeval_C,mul_zero]
    exact sub_eq_zero.mpr (he b)
  | add p r hp hr =>
    obtain ⟨q,hq,h⟩ := hp
    obtain ⟨u,hu,k⟩ := hr
    refine ⟨fun z => q z + u z, by simpa using hq.add hu, ?_⟩
    intro z he
    rw [map_add,map_add,map_add,mul_add,← h z he,← k z he]
    ring
  | monomial n b hp =>
    rw [pow_succ, ← mul_assoc]
    generalize C b * X ^ n = p at hp ⊢
    obtain ⟨q,hq,h⟩ := hp
    refine ⟨fun z => q z * x z a + y z (aeval a p), ?_, ?_⟩
    · simpa [derivative_mul] using (hq.mul (hx a)).add (hy (aeval a p))
    · intro z he
      rw [map_mul, aeval_X, map_mul, map_mul, mul_add, ← mul_assoc, ← h z he]
      ring

end Q484.Curve


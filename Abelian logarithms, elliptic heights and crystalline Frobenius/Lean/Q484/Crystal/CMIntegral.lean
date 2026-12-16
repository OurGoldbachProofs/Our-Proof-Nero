import Q484.Crystal.CoverOpen
import Q484.Crystal.FinitePoint

namespace Q484.Crystal

open Polynomial

/-- Every point of one principal open of the j-line lifts to the specified
open of an integral cover. This also handles inseparable towers. -/
theorem integral_cover_spread {k B : Type*} [Field k] [IsAlgClosed k]
    [CommRing B] [IsDomain B] [Algebra k B]
    (i : Polynomial k →ₐ[k] B) (hi : Function.Injective i)
    (hint : i.toRingHom.IsIntegral) (u : B) (hu : u ≠ 0) :
    ∃ f : Polynomial k, f ≠ 0 ∧ ∀ x : k, f.eval x ≠ 0 →
      ∃ y : B →ₐ[k] k, y (i X) = x ∧ y u ≠ 0 := by
  let : Algebra (Polynomial k) B := i.toRingHom.toAlgebra
  obtain ⟨d,hd,hs⟩ := open_of_integral_denominator (A := Polynomial k) (k := k)
    u hu (hint u)
  refine ⟨d,hd,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := integral_point_lift i hi hint (aeval x)
  refine ⟨y,?_,hs y.toRingHom ?_⟩
  · change (y.comp i) X = x
    rw [hy,aeval_X]
  · change (y.comp i) d ≠ 0
    rw [hy]
    simpa using hx

/-- A single relative endomorphism suffices. Injectivity is needed only
for restriction to the generic fibre, never for the closed fibres. -/
theorem spread_single_endomorphism {ι k B A R : Type*} [Field k] [IsAlgClosed k]
    [CommRing B] [IsDomain B] [Algebra k B] [Ring A] [Algebra ℚ A]
    [DivisionRing R] [Algebra ℚ R]
    (S : ι → Type*) [∀ t, Ring (S t)] [∀ t, Algebra ℚ (S t)] (j : ι → k)
    (i : Polynomial k →ₐ[k] B) (hi : Function.Injective i)
    (hint : i.toRingHom.IsIntegral) (u : B) (hu : u ≠ 0)
    (generic : A →ₐ[ℚ] R) (faithful : Function.Injective generic)
    (fibre : ∀ t, ∀ y : B →ₐ[k] k, y (i X) = j t → y u ≠ 0 → Nonempty (A →ₐ[ℚ] S t))
    (x : R) (a : A) (ha : generic a = x) :
    ∃ f : Polynomial k, f ≠ 0 ∧ ∀ t, f.eval (j t) ≠ 0 →
      ∃ z : S t, aeval z (minpoly ℚ x) = 0 := by
  obtain ⟨f,hf,hs⟩ := integral_cover_spread i hi hint u hu
  refine ⟨f,hf,?_⟩
  intro t ht
  obtain ⟨y,hy,hn⟩ := hs (j t) ht
  obtain ⟨φ⟩ := fibre t y hy hn
  have hz : aeval a (minpoly ℚ x) = 0 := by
    apply faithful
    rw [← aeval_algHom_apply,ha,minpoly.aeval,map_zero]
  exact ⟨φ a, by rw [aeval_algHom_apply,hz,map_zero]⟩

end Q484.Crystal



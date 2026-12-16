import Q473Plus.Effect.PositivePull
import Q473Plus.Effect.MatrixDenominator
namespace Q473Plus.Effect.Coleman
open Q473.Polar
open scoped Matrix
variable {E Γ R : Type*} [Ring E] [StarRing E] [NormedRing R] [StarRing R]
  [NormedSpace ℚ R] {P : ℕ}

theorem lift_criterion (γ : Γ → E ≃+* E)
    (adj : ∀ a f, γ a (star f) = star (γ a f))
    (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L)
    (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R)
    (inj : Function.Injective ι)
    (lift : ∀ M : Matrix (Fin 4) (Fin 4) R, (∀ i j, M i j ∈ L) → ∃ x, ι x = M)
    (invol : ∀ x y : invariantRing γ, y.val = star x.val → ι y = (ι x)ᴴ)
    (tr : E →+ ℤ) (pos : ∀ y : E, y ≠ 0 → 0 < tr (star y * y))
    (z : L) (s : PolarPrime P) :
    ∃ B : invariantRing γ, ι B = pullbackMatrix z.val s ∧
      (∀ x : E, x ≠ 0 → 0 < tr (star x * B.val * x)) ∧ star B.val = B.val ∧
      ∃ U : invariantRing γ, ι U = s.p • actionMatrix (shearAction z.val s) ∧
        star U.val * U.val = (s.p^2 : ℕ) • B.val := by
  obtain ⟨B,hB⟩ := lift _ (pullback_integral L hs s z)
  obtain ⟨U,hU⟩ := lift (s.p • actionMatrix (shearAction z.val s))
    (fun i j => (matrix_denom L hs s z i j).1)
  obtain ⟨V,hV⟩ := lift (s.p • actionMatrix (shearAction z.val s).symm)
    (fun i j => (matrix_denom L hs s z i j).2)
  let D : invariantRing γ := ⟨star U.val,fun a => by rw [adj, U.property a]⟩
  have inv : V*U = (s.p^2 : ℕ) • (1 : invariantRing γ) := by
    apply inj
    rw [map_mul, map_nsmul, map_one, hU, hV, smul_mul_assoc, mul_smul_comm,
      (inverse_action s z.val).2, ← mul_smul, pow_two]
  have pull : D*U = (s.p^2 : ℕ) • B := by
    apply inj
    rw [map_mul, map_nsmul, invol U D rfl, hU, hB, Matrix.conjTranspose_smul,
      star_trivial, smul_mul_assoc, mul_smul_comm, ← mul_smul, pow_two]
    rfl
  let C : invariantRing γ := ⟨star B.val,fun a => by rw [adj, B.property a]⟩
  have sym : C = B := by
    apply inj
    rw [invol B C rfl, hB]
    simp [pullbackMatrix]
  exact ⟨B,hB,positive_pull tr pos _ s.prime.ne_zero U.val V.val B.val
    (congrArg Subtype.val inv) (congrArg Subtype.val pull),
    congrArg Subtype.val sym,U,hU,congrArg Subtype.val pull⟩

end Q473Plus.Effect.Coleman

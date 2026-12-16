import Q484.Height.GLLift
import Q484.Height.WeierstrassKernel

namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
  (E : WeierstrassCurve.Affine K)


attribute [local instance] primeFact

def ellipticColumn (p : Nat.Primes)
    (b : killedBy p.val (Point (E.baseChange L)) ≃+ (ZMod p.val × ZMod p.val))
    (g : L ≃ₐ[K] L) :
    (ZMod p.val × ZMod p.val) →ₗ[ZMod p.val] (ZMod p.val × ZMod p.val) :=
  letI := weierstrassAction E L
  let t : killedBy p.val (Point (E.baseChange L)) →+
      killedBy p.val (Point (E.baseChange L)) :=
    { toFun := torsionTranslate p.val g
      map_zero' := Subtype.ext (smul_zero g)
      map_add' := fun x y => Subtype.ext (smul_add g x.val y.val) }
  (b.toAddMonoidHom.comp (t.comp b.symm.toAddMonoidHom)).toZModLinearMap p.val

def ellipticColumns (p : Nat.Primes)
    (b : killedBy p.val (Point (E.baseChange L)) ≃+ (ZMod p.val × ZMod p.val))
    (g : L ≃ₐ[K] L) (S : Matrix (Fin 2) (Fin 2) (ZMod p.val)) :
    Matrix (Fin 2) (Fin 2) (ZMod p.val) :=
  Matrix.of fun i j =>
    let x := ellipticColumn E p b g (S 0 j, S 1 j)
    if i = 0 then x.1 else x.2

/-- The comparison with the Tate representation is only needed on
two basis vectors. The same Galois element acts on both pure blocks. -/
theorem weierstrass_pure_open
    (b : ∀ p : Nat.Primes, killedBy p.val (Point (E.baseChange L)) ≃+
      (ZMod p.val × ZMod p.val))
    (ρ : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, (Matrix (Fin 2) (Fin 2) ℤ_[p.val])ˣ))
    (ho : IsOpen (Set.range ρ))
    (compare : ∀ p g, ∀ j : Fin 2,
      ellipticColumn E p (b p) g (if j = 0 then (1,0) else (0,1)) =
        ((glReduction p.val (ρ g p)).val 0 j,(glReduction p.val (ρ g p)).val 1 j)) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite,
      ∀ A : (Matrix (Fin 2) (Fin 2) (ZMod p.val))ˣ, ∃ g : L ≃ₐ[K] L,
        ∀ S T : Matrix (Fin 2) (Fin 2) (ZMod p.val),
          (ellipticColumns E p (b p) g S, ellipticColumns E p (b p) g T) =
            (A.val * S, A.val * T) := by
  filter_upwards [glReduction_open_image ρ ho] with p hp
  intro A
  obtain ⟨g, hg⟩ := hp A
  change glReduction p.val (ρ g p) = A at hg
  have h₀ := compare p g 0
  have h₁ := compare p g 1
  simp only [hg, if_true, one_ne_zero, if_false] at h₀ h₁
  have act (S : Matrix (Fin 2) (Fin 2) (ZMod p.val)) :
      ellipticColumns E p (b p) g S = A.val * S := by
    ext i j
    have decomp : (S 0 j, S 1 j) = S 0 j • ((1,0) : ZMod p.val × ZMod p.val) +
        S 1 j • ((0,1) : ZMod p.val × ZMod p.val) := by
      apply Prod.ext <;> simp
    simp only [ellipticColumns, Matrix.of_apply, decomp, map_add, map_smul,
      h₀, h₁, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [mul_comm]
  exact ⟨g, fun S T => Prod.ext (act S) (act T)⟩

end
end Q484.Height

import Q473Plus.Effect.RankCover

namespace Q473Plus.Effect.RankTables

open Matrix CornerTransport MulOpposite

universe u
variable {R : Type u} [Ring R] {k r : ℕ}

@[instance_reducible] def rightModule (e : R) : Module Rᵐᵒᵖ (ideal e) where
  smul a x := rightMul e a.unop x
  one_smul x := Subtype.ext (mul_one x.val)
  mul_smul a b x := Subtype.ext (mul_assoc x.val b.unop a.unop).symm
  smul_zero a := map_zero (rightMul e a.unop)
  smul_add a x y := map_add (rightMul e a.unop) x y
  add_smul a b x := Subtype.ext (mul_add x.val a.unop b.unop)
  zero_smul x := Subtype.ext (mul_zero x.val)

theorem degree {M : Type*} [AddCommGroup M] [Module R M]
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (b : Fin k → R) (basis : ∀ z : R, ∃ v : Fin k → ℤ, z = ∑ i, v i • b i)
    (tr : Rᵐᵒᵖ →+ ℤ)
    (cyclic : ∀ x y, tr (x * y) = tr (y * x))
    (Δ : ℕ) [NeZero Δ] (hd : (TraceDual.gram (op ∘ b) tr).det.natAbs = Δ)
    (coeff : Fin k → Fin k → Fin k → ℤ)
    (mult : ∀ j i, b i * b j = ∑ k, coeff j k i • b k)
    (regular : ∀ j, tr (op (b j)) = ∑ i, coeff j i i)
    (C : ℕ) (hC : 1 ≤ C)
    (branch : ∀ (s : ℕ) (L : Type u) [AddCommGroup L] [Module Rᵐᵒᵖ L],
      Nonempty (L ≃+ (Fin s → ℤ)) →
      Nonempty (MinimaData (op ∘ b) C s L) ∨ Nonempty (SplitData Rᵐᵒᵖ s L))
    (left : Nonempty (ideal e ≃+ (Fin r → ℤ)))
    (right : Nonempty (ideal f ≃+ (Fin r → ℤ)))
    {maxRank : ℕ} (hr : r ≤ maxRank)
    (x₀ y₀ : R) (a₀ : ℕ) (ha₀ : 0 < a₀) (hx₀ : f * x₀ * e = x₀) (hyx₀ : y₀ * x₀ = a₀ • e)
    {n g : ℕ} (hn : n ≤ g)
    (torsion : ∀ a : ℕ, 0 < a →
      {P : M | e • P = P ∧ a • P = 0}.Finite ∧
      {P : M | e • P = P ∧ a • P = 0}.ncard ≤ a ^ (2 * n))
    (divisible : ∀ a : ℕ, 0 < a → Function.Surjective (fun P : M => a • P)) :
    ∃ x : R, f * x * e = x ∧
      (∀ Q : M, f • Q = Q → ∃ P : M, e • P = P ∧ x • P = Q) ∧
      {P : M | e • P = P ∧ x • P = 0}.Finite ∧
      {P : M | e • P = P ∧ x • P = 0}.ncard ≤ ActionLists.degreeBound (blocks k C Δ maxRank) g := by
  have expansion (z : Rᵐᵒᵖ) : ∃ v : Fin k → ℤ, z = ∑ i, v i • (op ∘ b) i := by
    obtain ⟨v, hv⟩ := basis z.unop
    refine ⟨v, unop_injective ?_⟩
    simpa [Function.comp_def, -zsmul_eq_mul] using hv
  have mulOp (j i : Fin k) : (op ∘ b) j * (op ∘ b) i =
      ∑ t, coeff j t i • (op ∘ b) t := by
    apply unop_injective
    simpa [Function.comp_def, -zsmul_eq_mul] using mult j i
  have both (d : R) (hd' : Nonempty (ideal d ≃+ (Fin r → ℤ))) :
      ∃ Y ∈ tables k C Δ r r, ∃ E : ideal d ≃+ (Fin r → ℤ),
        ∀ i x, E (rightMul d (b i) x) = Y i *ᵥ E x := by
    let _ := rightModule d
    exact cover (op ∘ b) tr expansion cyclic Δ hd coeff mulOp regular C hC branch
      r r le_rfl (ideal d) hd'
  exact ActionBlock.degree he hf _ (block_mem k C Δ hr) b basis (both e left)
    (both f right) x₀ y₀ a₀ ha₀ hx₀ hyx₀ hn torsion divisible

end Q473Plus.Effect.RankTables

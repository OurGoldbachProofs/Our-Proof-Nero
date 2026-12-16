import Q484.Readout.GridJetValues

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ}

theorem sectionJet_galois {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (g : L ≃ₐ[K] L) (x y : fieldRows E.total L) (h : g • x = y)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (s : Γ(E.total.left, C.U)) (k : Fin n → ℕ) :
    g (sectionJet C D x hx s k) = sectionJet C D y hy s k := by
  subst y
  have he (a : Γ(E.total.left, C.U)) :
      g (sectionValue C.U a x.toMul.left hx) =
        sectionValue C.U a (g • x).toMul.left hy :=
    (sectionValue_embedding g.toRingEquiv.toRingHom C.U a x.toMul.left hx).symm
  simp only [sectionJet, algebraicJet, wordCoefficient, map_sum, apply_ite g,
    map_zero, map_div₀, map_natCast, he]

theorem gridBlock_smul [NeZero N] (Q : fieldRows E.total L)
    (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (g : L ≃ₐ[K] L) (x : FullGrid (Fin n) N) (j : Option (Fin n)) :
    g • gridBlock Q label x j = gridBlock Q label (fullGridPerm label hi ho Q hf g x) j := by
  cases j with
  | none =>
    change g • (x.1.val • Q + label x.2.1) =
      x.1.val • Q + label (torsionAction label hi ho g x.2.1 +
        x.1.val • shiftLabel label ho Q hf g)
    rw [smul_add, smul_comm g x.1.val, map_add, map_nsmul, label_torsionAction,
      label_shiftLabel, smul_sub]
    abel
  | some i => exact (label_torsionAction label hi ho g (x.2.2 i)).symm

end Q484.Readout

import Q484.JointCrystal.CurveTateContinuous

namespace Q484.JointCrystal
open Q484.Height
attribute [local instance] primeFact

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {W W₀ : WeierstrassCurve.Affine K} (d₁ : CurveBetti W L) (d₀ : CurveBetti W₀ L)
  (hdet : ∀ g p, (d₁.tate g p).val.det = (d₀.tate g p).val.det)

noncomputable def CurveBetti.sameDetTate :
    (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, sameDet ℤ_[p.val]) where
  toFun g p := ⟨(d₁.tate g p,d₀.tate g p), hdet g p⟩
  map_one' := by
    funext p
    apply Subtype.ext
    exact Prod.ext (congrFun (map_one d₁.tate) p) (congrFun (map_one d₀.tate) p)
  map_mul' g h := by
    funext p
    apply Subtype.ext
    exact Prod.ext (congrFun (map_mul d₁.tate g h) p) (congrFun (map_mul d₀.tate g h) p)

variable [Algebra.IsIntegral K L]

include hdet in
theorem CurveBetti.sameDetImage
    (image : (d₁.tate.range.FiniteIndex ∧
      ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (d₀.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (d₀.tate g p).val * A p) ∨
      (d₁.sameDetTate d₀ hdet).range.FiniteIndex) :
    (Continuous d₁.tate ∧ d₁.tate.range.FiniteIndex ∧
      ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (d₀.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (d₀.tate g p).val * A p) ∨
      ∃ t : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, sameDet ℤ_[p.val]),
        Continuous t ∧ t.range.FiniteIndex ∧ ∀ g p, (t g p).val = (d₁.tate g p,d₀.tate g p) := by
  rcases image with h | h
  · exact Or.inl ⟨d₁.tate_continuous,h⟩
  · exact Or.inr ⟨d₁.sameDetTate d₀ hdet,
      d₁.sameDet_continuous d₀ (d₁.sameDetTate d₀ hdet) (fun _ _ => rfl),h,fun _ _ => rfl⟩

end Q484.JointCrystal

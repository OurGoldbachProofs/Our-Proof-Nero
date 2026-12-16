import Q484.Katz.Isogeny
import Q484.Katz.Corollary

namespace Q484.Katz.ShortFamily
open CategoryTheory

variable {F K : Type*} [Field F] [NormedField K] [Algebra F K]
    [CharZero F] [CharZero K] [IsAlgClosed K] (D : ShortFamily F K)
    {C : Type*} [Category C] [Preadditive C] [CategoryTheory.Linear ℚ C]

/-- The isogeny and its dual in the rational category. Only the two
exceptional endomorphism fields need to be identified. -/
theorem distinct_classes (hs : D.slopeZero) (tr : D.transport) (sample : D.sampling)
    (sb83 : ∀ j, D.zeroAt j → j ≠ 0 → j ≠ 1728 →
      D.scalarEnd (shortG₂ j) (shortG₃ j))
    (X : K → C) (isog : K → K → Prop)
    (sb810 : ∀ j k, D.zeroAt j → D.zeroAt k → j ≠ k → isog j k →
      IsAlgebraic ℚ j ∧ IsAlgebraic ℚ k)
    (dual : ∀ j k, isog j k → ∃ (f : X j ⟶ X k) (g : X k ⟶ X j) (d : ℚ),
      d ≠ 0 ∧ f ≫ g = d • 𝟙 (X j) ∧ g ≫ f = d • 𝟙 (X k))
    {A B : Type*} [Field A] [Field B] [Algebra ℚ A] [Algebra ℚ B]
    (gauss : End (X 1728) ≃ₐ[ℚ] A) (eisenstein : End (X 0) ≃ₐ[ℚ] B)
    (i : A) (hi : i ^ 2 = -1) (w : B) (hw : w ^ 2 = -3)
    (span : ∀ x : B, ∃ a b : ℚ, x = algebraMap ℚ B a + algebraMap ℚ B b * w)
    {j k : K} (hj : D.zeroAt j) (hk : D.zeroAt k) (hne : j ≠ k) :
    ¬ isog j k := by
  refine Q484.Crystal.katz_zero_separation hne (isog j k) (sb810 j k hj hk hne)
    (D.zero_transcendental tr sample (D.slope_eigen hs) sb83 hj)
    (D.zero_transcendental tr sample (D.slope_eigen hs) sb83 hk) ?_
  intro pair h
  obtain ⟨f,g,d,hd,fg,gf⟩ := dual j k h
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact exceptional_pair gauss eisenstein i hi w hw span g f d hd gf fg
  · exact exceptional_pair gauss eisenstein i hi w hw span f g d hd fg gf

end Q484.Katz.ShortFamily

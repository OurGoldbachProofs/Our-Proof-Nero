import Q484.Signed.KummerDualBase

namespace Q484.Signed
open scoped PowerSeries.WithPiTopology
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

variable (p : ℕ) [Fact p.Prime] {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem selmerPowerSeriesLinear [Module (PowerSeries ℤ_[p]) A]
    [Module (PowerSeries ℤ_[p]) (KummerChar B)] (f : A →+ KummerChar B)
    (hleft : ∀ a b, Continuous (fun r : PowerSeries ℤ_[p] => f (r • a) b))
    (hright : ∀ (χ : KummerChar B) b, Continuous (fun r : PowerSeries ℤ_[p] => (r • χ) b))
    (hx : ∀ a, f ((PowerSeries.X : PowerSeries ℤ_[p]) • a) =
      (PowerSeries.X : PowerSeries ℤ_[p]) • f a) :
    ∀ (r : PowerSeries ℤ_[p]) a, f (r • a) = r • f a := by
  have constants (z : ℤ_[p]) (a : A) : f (PowerSeries.C z • a) = PowerSeries.C z • f a := by
    apply AddMonoidHom.ext
    intro b
    have hC : Continuous (PowerSeries.C (R := ℤ_[p])) := PowerSeries.WithPiTopology.continuous_C
    refine DenseRange.induction_on PadicInt.denseRange_natCast z ?_ ?_
    · exact isClosed_eq ((hleft a b).comp hC) ((hright (f a) b).comp hC)
    · intro n
      simp only [map_natCast,Nat.cast_smul_eq_nsmul,map_nsmul]
  have polynomials (q : Polynomial ℤ_[p]) :
      ∀ a, f ((q : PowerSeries ℤ_[p]) • a) = (q : PowerSeries ℤ_[p]) • f a := by
    induction q using Polynomial.induction_on with
    | C z => simpa only [Polynomial.coe_C] using constants z
    | add q s iq is' =>
      intro a
      rw [Polynomial.coe_add,add_smul,map_add,iq,is',add_smul]
    | monomial n z ih =>
      intro a
      rw [pow_succ,← mul_assoc,Polynomial.coe_mul,Polynomial.coe_X,mul_smul,ih,hx,mul_smul]
  intro r a
  apply AddMonoidHom.ext
  intro b
  refine DenseRange.induction_on (PowerSeries.WithPiTopology.denseRange_toPowerSeries ℤ_[p]) r ?_ ?_
  · exact isClosed_eq (hleft a b) (hright (f a) b)
  · intro q
    exact DFunLike.congr_fun (polynomials q a) b

theorem selmerStrictSmul [Module (PowerSeries ℤ_[p]) (KummerChar A)]
    [Module (PowerSeries ℤ_[p]) (KummerChar B)]
    (inc : A →+ B) (σ : B ≃+ B) (τ : A ≃+ A)
    (equiv : ∀ x, inc (τ x) = σ (inc x))
    (pairB : ∀ (χ : KummerChar B) b,
      ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) (σ b) + χ (σ b) = χ b)
    (pairS : ∀ (χ : KummerChar A) a,
      ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) (τ a) + χ (τ a) = χ a)
    (contB : ∀ (χ : KummerChar B) b, Continuous (fun r : PowerSeries ℤ_[p] => (r • χ) b))
    (contS : ∀ (χ : KummerChar A) a, Continuous (fun r : PowerSeries ℤ_[p] => (r • χ) a)) :
    ∀ (r : PowerSeries ℤ_[p]) (χ : KummerChar B) (x : A),
      (r • χ) (inc x) = (r • kummerPull inc χ) x := by
  have hx (χ : KummerChar B) : kummerPull inc ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) =
      (PowerSeries.X : PowerSeries ℤ_[p]) • kummerPull inc χ := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := τ.surjective x
    refine add_right_cancel (show _ + χ (inc (τ y)) = _ + χ (inc (τ y)) from ?_)
    refine Eq.trans ?_ (pairS (kummerPull inc χ) y).symm
    change ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) (inc (τ y)) + χ (inc (τ y)) = χ (inc y)
    rw [equiv,pairB]
  intro r χ x
  exact DFunLike.congr_fun (selmerPowerSeriesLinear p (kummerPull inc)
    (fun ψ y => contB ψ (inc y)) contS hx r χ) x

end Q484.Signed

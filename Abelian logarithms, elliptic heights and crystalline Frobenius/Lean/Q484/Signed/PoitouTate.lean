import Q484.Signed.PTCharacteristic
import Q484.Signed.PTTorsion
import Q484.Signed.PTInjective

namespace Q484.Signed

variable {R A X Y : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup A] [Module R A] [Module.IsTorsionFree R A]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

/-- Kato gives rank one and torsion freeness. The exact sequence begins
at the global module, and injectivity is proved only after nonvanishing. -/
theorem poitou_tate_characteristic (rank : Module.rank R A = 1)
    (f : A →ₗ[R] R) (j : R →ₗ[R] X) (k : X →ₗ[R] Y)
    (hfj : Function.Exact f j) (hjk : Function.Exact j k)
    (hk : Function.Surjective k) (hy : Module.IsTorsion R Y) (z : A) (hz : f z ≠ 0)
    (χ : Submodule R X → R) (h ξ g : R)
    (left : ∀ (W : Submodule R X) (u : (A ⧸ R ∙ z) →ₗ[R] (R ⧸ R ∙ f z))
        (v : (R ⧸ R ∙ f z) →ₗ[R] W), Function.Injective u → Function.Exact u v →
        Function.Surjective v → Associated (f z) (h * χ W))
    (right : Module.IsTorsion R X → ∀ (W : Submodule R X), Function.Injective W.subtype →
        Function.Exact W.subtype k → Function.Surjective k → Associated ξ (χ W * g)) :
    Function.Injective f ∧ Module.IsTorsion R X ∧ Associated (f z * g) (ξ * h) := by
  have hi := (ptInjective rank f z hz).1
  have ht := ptTorsion f j k hfj hjk hy z hz
  exact ⟨hi, ht, pt_characteristic f j k hi hfj hjk hk z χ h (f z) ξ g left (right ht)⟩

end Q484.Signed

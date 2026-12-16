import Q484.Signed.CharacteristicLength

namespace Q484.Signed

variable {R A X Y : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [NormalizationMonoid R] [DecidableEq R]
    [AddCommGroup A] [Module R A] [Module.IsTorsionFree R A]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

theorem poitou_tate_length (rank : Module.rank R A = 1)
    (f : A →ₗ[R] R) (j : R →ₗ[R] X) (k : X →ₗ[R] Y)
    (hfj : Function.Exact f j) (hjk : Function.Exact j k)
    (hk : Function.Surjective k) (hy : Module.IsTorsion R Y) (z : A) (hz : f z ≠ 0)
    {h ξ g : R}
    (hh : IsLocalCharacteristic (A ⧸ R ∙ z) h)
    (hf : IsLocalCharacteristic (R ⧸ R ∙ f z) (f z))
    (hξ : Module.IsTorsion R X → IsLocalCharacteristic X ξ)
    (hg : IsLocalCharacteristic Y g) :
    Associated (f z * g) (ξ * h) := by
  have hi := (ptInjective rank f z hz).1
  have ht := ptTorsion f j k hfj hjk hy z hz
  obtain ⟨u, v, _, _, hu, huv, hvk, hs⟩ := quotient_signed_exact f j k hi hfj hjk hk z
  exact characteristic_four_term u v k hu huv hvk hs hh hf (hξ ht) hg

end Q484.Signed

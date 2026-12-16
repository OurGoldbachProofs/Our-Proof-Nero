import Q473Plus.Volume.NormalTest
import Q473Plus.Volume.NormalBig

namespace Q473Plus.Volume

variable {A M I : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    [∀ i, IsDomain (R i)] [∀ i, IsNoetherianRing (R i)] [∀ i, IsIntegrallyClosed (R i)]
    (chart : ∀ i, M →ₗ[ℂ] R i) (y : ∀ i, R i) (hy : ∀ i, y i ≠ 0)

include hy in
theorem normal_sections_iff (s : M) :
    s ∈ normalSections chart y ↔
    ∀ i (P : Ideal (R i)) [P.IsPrime], P.height ≤ 1 →
      algebraMap (R i) (Localization.AtPrime P) (y i) ∣
        algebraMap (R i) (Localization.AtPrime P) (chart i s) := by
  constructor
  · intro h i P _ _
    exact map_dvd _ (h i)
  · intro h i
    exact normal_dvd_of_localizations (y i) (chart i s) (hy i) (h i)

noncomputable def extend_normal (pull : A →ₗ[ℂ] M)
    (h : ∀ s i (P : Ideal (R i)) [P.IsPrime], P.height ≤ 1 →
      algebraMap (R i) (Localization.AtPrime P) (y i) ∣
        algebraMap (R i) (Localization.AtPrime P) (chart i (pull s))) :
    A →ₗ[ℂ] normalSections chart y :=
  pull.codRestrict _ fun s => (normal_sections_iff chart y hy (pull s)).mpr (h s)

theorem extend_normal_injective (pull : A →ₗ[ℂ] M)
    (h : ∀ s i (P : Ideal (R i)) [P.IsPrime], P.height ≤ 1 →
      algebraMap (R i) (Localization.AtPrime P) (y i) ∣
        algebraMap (R i) (Localization.AtPrime P) (chart i (pull s)))
    (hinj : Function.Injective pull) :
    Function.Injective (extend_normal chart y hy pull h) :=
  fun _ _ he => hinj (congrArg Subtype.val he)

end Q473Plus.Volume

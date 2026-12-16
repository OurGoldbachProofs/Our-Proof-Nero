import Q473Plus.Volume.NormalBig
import Q473Plus.Volume.FiniteModel
import Q473Plus.Volume.FixedCone
import Q473Plus.Volume.Codimension
import Q473Plus.Volume.LocalCorrection

open Filter Topology Module
namespace Q473Plus.Volume

structure FixedChart (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] where
  A : Type
  [aa : AddCommGroup A]
  [am : Module ℂ A]
  [af : FiniteDimensional ℂ A]
  M : Type
  [ma : AddCommGroup M]
  [mm : Module ℂ M]
  I : Type
  R : I → Type
  [rr : ∀ i, CommRing (R i)]
  [ra : ∀ i, Algebra ℂ (R i)]
  [dom : ∀ i, IsDomain (R i)]
  [noeth : ∀ i, IsNoetherianRing (R i)]
  [normal : ∀ i, IsIntegrallyClosed (R i)]
  y : ∀ i, R i
  hy : ∀ i, y i ≠ 0
  chart : ∀ i, M →ₗ[ℂ] R i
  pull : A →ₗ[ℂ] M
  faithful : Function.Injective pull
  correctionAt : ∀ s i (P : Ideal (R i)) [P.IsPrime], P.height ≤ 1 →
    LocalCorrection (Localization.AtPrime P) m
      (algebraMap (R i) (Localization.AtPrime P) (y i))
      (algebraMap (R i) (Localization.AtPrime P) (chart i (pull s)))
  frames : normalSections chart y ≃ₗ[ℂ] V

namespace FixedChart
attribute [instance] aa am af ma mm rr ra dom noeth normal
variable {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : FixedChart m V)

noncomputable def inclusion : F.A →ₗ[ℂ] V :=
  F.frames.toLinearMap.comp (extend_normal F.chart F.y F.hy F.pull
    (fun s i P _ h => (F.correctionAt s i P h).dvd))

theorem injective : Function.Injective F.inclusion := by
  intro x y h
  apply F.faithful
  exact congrArg Subtype.val (F.frames.injective h)

end FixedChart

theorem big_from_fixed_cover {K : Type} [Field K] [Algebra ℂ K]
    {sections : ℕ → Submodule ℂ K} [∀ k, FiniteDimensional ℂ (sections k)]
    {m : ℕ → ℕ} {r d : ℕ}
    (F : FiniteModel K sections (fun k => (m k : ℝ)) r d)
    (N : ∀ k, FixedChart (m k) (F.pull k))
    (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop) (hp : ∀ k, 0 < m k)
    {growth base : ℝ} (hg : 0 < growth)
    (source : Tendsto (fun k => (Nat.factorial (r+1) : ℝ) / (m k : ℝ) ^ (r+1) *
      finrank ℂ (N k).A) atTop (𝓝 growth))
    (hs : Tendsto (fun k => (Nat.factorial (r+1) : ℝ) / (m k : ℝ) ^ (r+1) *
      finrank ℂ (sections k)) atTop (𝓝 base)) : 0 < base := by
  exact big_from_normal_sections (Y := fun k => (N k).A) (V := fun k => ↥(F.pull k))
    (scale := fun k => (Nat.factorial (r+1) : ℝ) / (m k : ℝ) ^ (r+1))
    (fun k => (N k).inclusion) (fun k => (N k).injective) (fun _ => by positivity)
    hg source (F.volume hm (fun k => by exact_mod_cast hp k) hs)

end Q473Plus.Volume

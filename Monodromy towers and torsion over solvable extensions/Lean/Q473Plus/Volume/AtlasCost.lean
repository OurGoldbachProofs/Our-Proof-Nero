import Q473Plus.Volume.ToricAtlas

open scoped Classical
open Module

namespace Q473Plus.Volume.Cartier

structure Resolution (ι : Type) (m : ℕ) where
  A : Type
  [aAdd : AddCommGroup A]
  [aModule : Module ℂ A]
  [aFinite : FiniteDimensional ℂ A]
  M : Type
  [mAdd : AddCommGroup M]
  [mModule : Module ℂ M]
  [mFinite : FiniteDimensional ℂ M]
  I : Type
  [iFinite : Finite I]
  J : Type
  R : I → Type
  [rRing : ∀ i, CommRing (R i)]
  [rAlg : ∀ i, Algebra ℂ (R i)]
  [rDom : ∀ i, IsDomain (R i)]
  S : J → Type
  [sRing : ∀ j, CommRing (S j)]
  [sAlg : ∀ j, Algebra ℂ (S j)]
  [sDom : ∀ j, IsDomain (S j)]
  chart : ∀ i, A →ₗ[ℂ] R i
  logChart : ∀ j, M →ₗ[ℂ] S j
  center : J → I
  pullRing : ∀ j, R (center j) →+* S j
  x : ι → ∀ i, R i
  hx : ∀ v i, x v i ≠ 0
  [noeth : ∀ v i, IsNoetherianRing (Fibre (x v) i)]
  B : ∀ v, BoundaryAtlas chart (x v) m
  [bFinite : ∀ v, FiniteDimensional ℂ (B v).sections]
  ray : J → Ray
  ε : ℚ
  hε : 0 ≤ ε
  C : ∀ j, ToricPatch (ray j) m ε (S j)
  D : ∀ j, BranchData (ray j) ε ι
  eqn : ∀ j h, Associated (pullRing j (x ((D j).label h) (center j)))
    (if (D j).selected then (C j).extracted else 1)
  pull : A →ₗ[ℂ] M
  faithful : ∃ j, Function.Injective (chart (center j)) ∧
    Function.Injective (pullRing j) ∧ (C j).multiplier ≠ 0
  transition : ∀ j s, logChart j (pull s) =
    (C j).multiplier * pullRing j (chart (center j) s)

namespace Resolution
attribute [instance] aAdd aModule aFinite mAdd mModule mFinite iFinite rRing rAlg rDom
  sRing sAlg sDom noeth bFinite
variable {ι : Type} {m : ℕ} (X : Resolution ι m)

noncomputable def data : Restrictions ι m :=
  restrictionsFromToricCharts m X.chart X.logChart X.center X.pullRing X.x X.hx X.B
    X.ray X.hε X.C X.D X.eqn X.pull X.faithful X.transition

def regular : Submodule ℂ X.M :=
  globalVanishing X.logChart (fun j => (X.C j).z (X.C j).a) m

theorem source_rank : finrank ℂ (X.data.V 0) = finrank ℂ X.A := by
  change finrank ℂ ↥(⨅ v, globalVanishing X.chart (X.x v) (min 0 m)) = _
  have h : (⨅ v, globalVanishing X.chart (X.x v) (min 0 m)) = ⊤ := by
    simp [globalZero]
  exact (congrArg (fun U : Submodule ℂ X.A => finrank ℂ U) h).trans
    (by simp)

theorem target_rank : finrank ℂ X.data.P = finrank ℂ X.regular := rfl

theorem boundary_rank (v : ι) :
    finrank ℂ (X.data.W v) = finrank ℂ (X.B v).sections := rfl

theorem cost [Fintype ι] :
    finrank ℂ X.A ≤ finrank ℂ X.regular + m * ∑ v, finrank ℂ (X.B v).sections := by
  rw [← X.source_rank, ← X.target_rank]
  exact section_cost X.data.V X.data.W m X.data.restrict X.data.advance
    X.data.advance_injective X.data.extend X.data.extend_injective

end Resolution
end Q473Plus.Volume.Cartier

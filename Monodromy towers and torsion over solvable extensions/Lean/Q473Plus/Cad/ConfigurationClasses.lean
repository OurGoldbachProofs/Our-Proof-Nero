import Q473Plus.Cad.ChartClasses
import Q473Plus.Cad.ResidueSpecialization
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus.Cad

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
  {C X G Γ ι : Type} [TopologicalSpace C] [NoetherianSpace C]
  [Group G] [Group Γ] [_root_.Finite ι] [MulAction G ι]

theorem configuration_classes (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I]
    (cfg : X → C) (A : StalkAction G Γ ι)
    (E : X → IntermediateField F Ω) (σ : X → (Ω ≃ₐ[F] Ω) →* G)
    (τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Γ) (e : ∀ x, (E x →ₐ[F] Ω) ≃ ι)
    (equivariance : ∀ x, ∀ g : Ω ≃ₐ[F] Ω,
      e x (g.toAlgHom.comp (E x).val) = σ x g • e x (E x).val)
    (comparison : ∀ x, ∀ g : Ω ≃ₐ[E x] Ω,
      A.act (σ x (g.restrictScalars F)) (e x (E x).val) = τ x g)
    (lang : Uniform) (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    (charts : HasCharts p I cfg (fun x => (σ x).range) t K) :
    FiniteClasses (fun x => (τ x).range) univ := by
  obtain ⟨S,hs,rep⟩ := chart_classes p I cfg (fun x => (σ x).range) lang t ht K charts
  obtain ⟨R,hr,h⟩ := A.specialization_classes E σ τ e equivariance comparison S hs
    (fun x => rep x (mem_univ x))
  exact ⟨R,hr,fun x _ => h x⟩

theorem degree_classes (degree : X → ℕ) (M : X → Subgroup Γ) (d : ℕ)
    (bounded : ∀ x, degree x ≤ d)
    (fixed : ∀ i : Fin (d+1), FiniteClasses (fun x : {x // degree x = i.val} => M x.val) univ) :
    FiniteClasses M univ := by
  classical
  unfold FiniteClasses at fixed
  choose R hr rep using fixed
  refine ⟨⋃ i, R i,finite_iUnion hr,fun x _ => ?_⟩
  let i : Fin (d+1) := ⟨degree x,Nat.lt_succ_of_le (bounded x)⟩
  obtain ⟨H,hH,a,eq⟩ := rep i ⟨x,rfl⟩ (mem_univ _)
  exact ⟨H,mem_iUnion.mpr ⟨i,hH⟩,a,eq⟩
end Q473Plus.Cad

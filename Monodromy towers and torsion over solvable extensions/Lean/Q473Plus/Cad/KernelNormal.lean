import Q473Plus.Cad.KernelStabilizes
import Q473Plus.Cad.KernelAction
open Set
namespace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {G A L : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra.IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]

theorem kernel_normal (ρ : G →* Aˣ) (hc : Continuous (fun g => (ρ g : A)))
    (H U : Subgroup G) (f : L →ₗ[ℚ] A) (D : LieIdeal ℚ L)
    (hd : ∀ x, x ∈ D ↔ f x ∈ tangentCore ℚ_[p] ρ H)
    (hst : ∀ g ∈ U, ∀ Y ∈ tangentCore ℚ_[p] ρ H, adjointMatrix ρ g Y ∈ tangentCore ℚ_[p] ρ H)
    (dense : Dense {g : U | ∃ a : L ≃ₗ⁅ℚ⁆ L, ∀ x, f (a x) = adjointMatrix ρ g.val (f x)}) :
    ((retainedKernel ρ f D).comap U.subtype).Normal := by
  constructor
  intro n hn g
  let C := {x : U | x⁻¹ * n * x ∈ (retainedKernel ρ f D).comap U.subtype}
  have cl : IsClosed C := (retainedKernel_closed ρ hc f D).preimage
    (show Continuous (fun x : U => (x⁻¹ * n * x : U).val) by fun_prop)
  have sub : {g : U | ∃ a : L ≃ₗ⁅ℚ⁆ L, ∀ x, f (a x) = adjointMatrix ρ g.val (f x)} ⊆ C := by
    rintro x ⟨a,ha⟩
    obtain ⟨P,hP⟩ := induced_permutation ρ H f D hd x.val a ha
      (hst _ x.property) (hst _ (U.inv_mem x.property))
    intro y hy
    have h := (show n.val ∈ retainedKernel ρ f D from hn) _ (P ⟨y,hy⟩).property
    rw [hP,ha] at h
    change (ρ n.val : A) * ((ρ x.val : A) * f y * (ρ x.val⁻¹ : A)) =
      (ρ x.val : A) * f y * (ρ x.val⁻¹ : A) * (ρ n.val : A) at h
    have eq := congrArg (fun z : A => (ρ x.val⁻¹ : A) * z * (ρ x.val : A)) h
    change (ρ (x.val⁻¹ * n.val * x.val) : A) * f y = f y * (ρ (x.val⁻¹ * n.val * x.val) : A)
    simpa [mul_assoc] using eq
  have h : g⁻¹ ∈ C := (closure_minimal sub cl) (dense _)
  change (g⁻¹)⁻¹ * n * g⁻¹ ∈ (retainedKernel ρ f D).comap U.subtype at h
  rwa [inv_inv] at h
end Q473Plus.Cad

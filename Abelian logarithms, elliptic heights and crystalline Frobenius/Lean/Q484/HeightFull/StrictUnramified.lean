import Q484.HeightFull.StrictOrbit
import Q484.HeightFull.BoundedField
import Q484.Division.Restrict

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntermediateField
variable {K Ω I J : Type} [Field K] [Field Ω] [Algebra K Ω] [NumberField K]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

/-- A compatible choice of local field is made after choosing the prolongation w.
Only the lift of inertia that fixes this field is used. -/
def StrictModels (N : ℕ) (q : fieldRows G Ω)
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω)) (S : Finset ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → l ∉ S → ¬ l ∣ N →
    ∀ v : Ideal (𝓞 K), v.IsMaximal → v.LiesOver (Ideal.span {(l : ℤ)}) →
    ∀ F : IntermediateField K Ω, ∀ [NumberField F] [IsGalois K F],
    ∀ w : Ideal (𝓞 F), w.IsMaximal → w.LiesOver v →
    ∃ H : IntermediateField K Ω, IntegralModelAt G B N q i p H ∧
      ∀ σ : F ≃ₐ[K] F, (∀ x : 𝓞 F, σ • x - x ∈ w) →
      ∃ τ : Ω ≃ₐ[K] Ω, (∀ x : F, τ (x : Ω) = (σ x : Ω)) ∧ ∀ z : H, τ (z : Ω) = z

theorem strict_unramified (N : ℕ) [NeZero N] (q : fieldRows G Ω)
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (S : Finset ℕ) (models : StrictModels G B N q i p S)
    (F : IntermediateField K Ω) [NumberField F] [IsGalois K F]
    (he : F = columnMinimal K Ω G B N q) :
    unramifiedOutside K F (S ∪ N.primeFactors) := by
  apply columnMinimal_unramified G B N q F he
  intro l hl hbad v hv hvp w hw hwv σ hσ
  have hS : l ∉ S := fun h => hbad (Finset.mem_union_left _ h)
  have hd : ¬ l ∣ N := fun h => hbad (Finset.mem_union_right _
    (Nat.mem_primeFactors.mpr ⟨hl,h,NeZero.ne _⟩))
  obtain ⟨H,model,lift⟩ := models l hl hS hd v hv hvp F w hw hwv
  obtain ⟨τ,hτ,fix⟩ := lift σ hσ
  exact ⟨τ,hτ,integral_model_fixes G B N q i p hi hex H model τ fix⟩

theorem unramified_composite [Normal K Ω]
    (D M F : IntermediateField K Ω) [NumberField D] [NumberField M] [NumberField F]
    [IsGalois K D] [IsGalois K M] [IsGalois K F]
    (h : F = D ⊔ M) (T : Finset ℕ) (hD : unramifiedOutside K D T)
    (hM : unramifiedOutside K M T) : unramifiedOutside K F T := by
  apply unramifiedOutside_of_inertia
  intro l hl hbad v hv hvp w hw hwv σ hσ x
  have h₁ := lift_fixes_unramified D F (h ▸ le_sup_left) T hD l hl hbad v hv hvp w hw hwv σ hσ
  have h₂ := lift_fixes_unramified M F (h ▸ le_sup_right) T hM l hl hbad v hv hvp w hw hwv σ hσ
  let E : IntermediateField K Ω :=
    { carrier := {y | σ.liftNormal Ω y = y}
      mul_mem' := fun {x y} hx hy => by change σ.liftNormal Ω (x*y) = x*y; rw [map_mul,hx,hy]
      add_mem' := fun {x y} hx hy => by change σ.liftNormal Ω (x+y) = x+y; rw [map_add,hx,hy]
      inv_mem' := fun {x} hx => by change σ.liftNormal Ω x⁻¹ = x⁻¹; rw [map_inv₀,hx]
      zero_mem' := map_zero _
      one_mem' := map_one _
      algebraMap_mem' := fun a => (σ.liftNormal Ω).commutes a }
  have le : F ≤ E := by rw [h]; exact sup_le (fun _ hx => h₁ _ hx) (fun _ hx => h₂ _ hx)
  have ht : σ.liftNormal Ω (algebraMap F Ω x) = algebraMap F Ω x := le x.property
  rw [AlgEquiv.liftNormal_commutes] at ht
  exact (algebraMap F Ω).injective ht

end Q484.Height

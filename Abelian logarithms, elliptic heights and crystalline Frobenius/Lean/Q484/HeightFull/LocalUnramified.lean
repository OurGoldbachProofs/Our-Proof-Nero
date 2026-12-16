import Q484.HeightFull.MinimalLocal
import Q484.HeightFull.LocalIndex

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntermediateField IsLocalRing
variable {K Ω I J : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

def LocalModels (N : ℕ) (q : fieldRows G Ω)
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω)) (S : Finset ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → l ∉ S → ¬ l ∣ N →
    ∀ v : Ideal (𝓞 K), v.IsMaximal → v.LiesOver (Ideal.span {(l : ℤ)}) →
    ∃ H : IntermediateField K Ω, IntegralModelAt G B N q i p H ∧
      ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsLocalRing O)
        (_ : IsIntegrallyClosed O) (_ : Algebra O H) (_ : IsFractionRing O H)
        (j : 𝓞 K →+* O), (∀ x : 𝓞 K, algebraMap O H (j x) = algebraMap K H x) ∧
        v = Ideal.comap j (maximalIdeal O) ∧ ∃ x ∈ v, j x ∉ maximalIdeal O ^ 2

theorem local_unramified [IsGalois K Ω] (N : ℕ) [NeZero N] (q : fieldRows G Ω)
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (S : Finset ℕ) (models : LocalModels G B N q i p S)
    (F : IntermediateField K Ω) [NumberField F] [IsGalois K F]
    (he : F = columnMinimal K Ω G B N q) :
    unramifiedOutside K F (S ∪ N.primeFactors) := by
  intro l hl hbad v hv hvp w hw hwv
  have hS : l ∉ S := fun h => hbad (Finset.mem_union_left _ h)
  have hd : ¬ l ∣ N := fun h => hbad (Finset.mem_union_right _
    (Nat.mem_primeFactors.mpr ⟨hl,h,NeZero.ne _⟩))
  obtain ⟨H,model,O,ring,domain,localRing,closed,alg,frac,j,hj,place,uniformizer⟩ :=
    models l hl hS hd v hv hvp
  have le : F ≤ H := by rw [he]; exact minimal_le_local G B N q i p hi hex H model
  exact local_index (inclusion le) v w j hj place uniformizer

end Q484.Height

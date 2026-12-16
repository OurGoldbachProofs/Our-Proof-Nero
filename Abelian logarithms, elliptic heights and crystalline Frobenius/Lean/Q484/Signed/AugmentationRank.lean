import Q484.Signed.AugmentationFinite
import Q484.Signed.SelmerDual
import Q484.Signed.KummerPointsJoin

namespace Q484.Signed
open scoped TensorProduct

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

theorem augmentationDualSurjective (p : ℕ) [Fact p.Prime] {C S B : Type*}
    [AddCommGroup C] [AddCommGroup S] [AddCommGroup B]
    [Module ℤ_[p] (KummerChar C)] [Module.Finite ℤ_[p] (KummerChar C)]
    [Module ℤ_[p] (KummerChar B)]
    (X : B →+ B) (i : S →+ X.ker) (hi : Function.Injective i)
    (f : C →+ S) (hf : Function.Injective f)
    (E : Module.End ℤ_[p] (KummerChar B)) (hE : ∀ χ, E χ = χ.comp X) :
    ∃ F : (KummerChar B ⧸ LinearMap.range E) →ₗ[ℤ_[p]] KummerChar C,
      Function.Surjective F := by
  let j := X.ker.subtype.comp (i.comp f)
  have hj : Function.Injective j := Subtype.val_injective.comp (hi.comp hf)
  let t := padicAutomatic p (selmerDual (AddCircle (1 : ℚ)) j)
  have ht : Function.Surjective t := selmerDual_surjective (AddCircle (1 : ℚ)) j hj
  have hk : LinearMap.range E ≤ LinearMap.ker t := by
    rintro _ ⟨χ, rfl⟩
    rw [LinearMap.mem_ker, hE]
    apply AddMonoidHom.ext
    intro x
    change χ (X (i (f x)).val) = 0
    rw [show X (i (f x)).val = 0 from (i (f x)).property, map_zero]
  refine ⟨E.range.liftQ t hk, ?_⟩
  intro ψ
  obtain ⟨χ, hχ⟩ := ht ψ
  exact ⟨E.range.mkQ χ, hχ⟩

theorem augmentationRank (p : ℕ) [Fact p.Prime] (P : Type*) [AddCommGroup P]
    [Module.Finite ℤ P] {S B : Type*} [AddCommGroup S] [AddCommGroup B]
    [Module ℤ_[p] (KummerChar (P ⊗[ℤ] ↥(kummerPrimary p)))]
    [Module ℤ_[p] (KummerChar B)]
    [Module (PowerSeries ℤ_[p]) (KummerChar B)]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) (KummerChar B)]
    [Module.Finite (PowerSeries ℤ_[p]) (KummerChar B)]
    (X : B →+ B) (i : S →+ X.ker) (hi : Function.Injective i)
    (f : (P ⊗[ℤ] kummerPrimary p) →+ S) (hf : Function.Injective f)
    (E : Module.End ℤ_[p] (KummerChar B))
    (actionX : ∀ χ, E χ = (PowerSeries.X : PowerSeries ℤ_[p]) • χ)
    (hE : ∀ χ, E χ = χ.comp X) :
    Module.finrank ℤ P ≤ Module.finrank ℤ_[p] (KummerChar B ⧸ LinearMap.range E) := by
  haveI := kummerPointsFinite p P
  haveI := (augmentationFinite p E actionX).2
  obtain ⟨F, hF⟩ := augmentationDualSurjective p X i hi f hf E hE
  have hr := F.ker.finrank_quotient_add_finrank
  rw [(F.quotKerEquivOfSurjective hF).finrank_eq,
    Module.finrank_eq_card_basis (kummerPointsIntegralBasisOfEquiv p P _ (kummerPointsEquiv p P)),
    Fintype.card_fin] at hr
  rw [← hr]
  exact Nat.le_add_right _ _

end Q484.Signed

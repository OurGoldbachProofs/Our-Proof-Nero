import Q473Plus.Surface.AdelicSelection
import Q473Plus.Surface.AdelicAway

namespace Q473Plus.Surface

open scoped commutatorElement

/-- The same finite extension realizes every chosen local image. The commutator
clause applies directly to supportedComm_fixedZero at every remaining place. -/
theorem simultaneousField {I : Type*} [Fintype I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {F : ℕ → Type*} [∀ p, Group (F p)] [∀ p, TopologicalSpace (F p)]
    (ρ : (L ≃ₐ[K] L) →* ∀ p, F p) (cont : Continuous ρ) (image : ρ.range.index = 2) :
    ∃ p : I → ℕ, Function.Injective p ∧ (∀ i, selectedPrime (q i) (p i)) ∧
      ∀ V : ∀ i, Subgroup (F (p i)), (∀ i, IsOpen (V i : Set (F (p i)))) →
      (∀ i (x : V i), ∃ y : V i, y^2 = x) →
      ∃ E : IntermediateField K L, FiniteDimensional K E ∧
        (∀ i, E.fixingSubgroup.map ((Pi.evalMonoidHom F (p i)).comp ρ) = V i) ∧
        ∀ l ∉ Set.range p, ∀ x y : F l, ∃ g : E.fixingSubgroup, ρ g.val l = ⁅x,y⁆ := by
  obtain ⟨p,inj,good,realize⟩ := simultaneousImages q hq ρ cont image
  refine ⟨p,inj,good,?_⟩
  intro V op sq
  obtain ⟨H,hH,exactImage,away⟩ := realize V op sq
  let U : OpenSubgroup (L ≃ₐ[K] L) := ⟨H,hH⟩
  let D : ClosedSubgroup (L ≃ₐ[K] L) := ⟨H,U.isClosed⟩
  let E := IntermediateField.fixedField H
  have eq : E.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField D
  refine ⟨E,(InfiniteGalois.isOpen_iff_finite E).mp ?_,?_⟩
  · rw [eq]
    exact hH
  · rw [eq]
    exact ⟨exactImage,away⟩

end Q473Plus.Surface

import Q484.MixedFull.StdRoot
import Q484.Mixed.OrientedRoot

namespace Q484.Mixed

theorem oriented_division {K L : Type} [Field K] [NumberField K] [Field L]
    [CharZero L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    [IsAlgClosed L] (h : ∃ i : K, i ^ 2 = -1) :
    ∃ i : K, i ^ 2 = -1 ∧ ∀ F : IntermediateField K L,
      ∃ σ : F →ₐ[ℚ] ℂ, (∀ x : F, σ x = algebraMap L ℂ (x : L)) ∧
        σ (algebraMap K F i) = Complex.I ∧
        ∀ (N : ℕ) [NeZero N],
          (∀ t : Lˣ, t ^ N = 1 → ∃ u : Fˣ, Units.map (algebraMap F L).toMonoidHom u = t) →
          ∃ ζ : F, σ ζ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ ^ N = 1 := by
  obtain ⟨i,hi,hF⟩ := node_embedding_tower (L := L) h
  refine ⟨i,hi,fun F => ?_⟩
  obtain ⟨σ,hσ,hor⟩ := hF F
  refine ⟨σ,hσ,hor,?_⟩
  intro N _ hμ
  obtain ⟨ζ,hs,hpow⟩ := stdRoot hμ
  exact ⟨ζ,(hσ ζ).trans hs,hpow⟩

end Q484.Mixed

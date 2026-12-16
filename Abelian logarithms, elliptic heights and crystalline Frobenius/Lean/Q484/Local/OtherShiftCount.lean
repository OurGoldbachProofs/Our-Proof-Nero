import Q484.Local.OtherShiftBase
import Q484.Local.OrderedLoci
import Q484.Local.RelativeBad

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Division
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem otherShiftCount {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    [IsAlgClosed L] [Algebra K L] (count : powerTorsionSource K L)
    {A : AbelianVariety K} (E : VectorExtension A)
    {D : Over (Spec (.of K))} (j : D ⟶ A.variety) (hc : EffectiveCartierImmersion j.left)
    (g : ℕ) (hg : 0 < g) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) :
    ∃ C : ℕ, ∀ {F : Type} [Field F] [Algebra K F] (σ : F →ₐ[K] L)
      {n N : ℕ} [NeZero N] (label : (Fin n → ZMod N) →+ E.ambientPoints F),
      Function.Injective label → ∀ {P : Type} (S : Finset P), S.card = g+1 → ∀ a,
        (relativeSchemeLoci (fieldSpecMap K F) j
          (fun (_ : Option (Fin n)) z => (E.project _ (label z)).toMul) g S a).card ≤
          C * N ^ (2 * (g + (g+1)*(g-1))) := by
  obtain ⟨C,hC⟩ := geometricCounts (closedTorsion_of_power count) A D j g hg hdim hc
    (fieldSpecMap K L)
  refine ⟨C,?_⟩
  intro F _ _ σ n N _ label hi P S hS a
  let z := fun (_ : Option (Fin n)) t => (E.project _ (label t)).toMul
  have eq (t : Fin n → ZMod N) :
      changeArrow σ ≫ (E.project _ (label t)).toMul =
        (receivingTranslate E label σ 0 t).toMul := by
    unfold receivingTranslate
    rw [zero_add]
    change changeArrow σ ≫ (label t).toMul ≫ E.projection =
      (changeArrow σ ≫ (label t).toMul) ≫ E.projection
    rw [Category.assoc]
  rw [← relativeSchemeLoci_change σ j z g S a]
  refine relativeCount A j (fieldSpecMap K L) g (hC N (NeZero.pos N))
    (fun b t => changeArrow σ ≫ z b t) ?_ ?_ S hS a
  · intro b t u h
    apply receivingTranslate_injective E label σ 0 hi (NeZero.ne N)
    exact Additive.toMul.injective ((eq t).symm.trans (h.trans (eq u)))
  · intro b t
    unfold z
    rw [eq]
    exact congrArg Additive.toMul
      (receiving_translate_torsion E label σ 0 (by rw [map_zero,smul_zero]) t)

end Q484.Local

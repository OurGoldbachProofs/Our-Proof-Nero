import Q484.Mixed.VectorPoints
import Q484.Mixed.VectorKernel

namespace Q484.Mixed
open scoped CategoryTheory.MonObj
open CategoryTheory Q484.Geometry

variable {K F I : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
  {A : AbelianVariety K} (E : VectorExtension A) (T : Type)
  {N : ℕ} [NeZero N] (label : (I → ZMod N) →+ vectorPoints E T F)

/-- All fibres above projected torsion labels have exactly the cardinality
of the toric torsion. The argument does not choose a splitting of the labels. -/
theorem projected_fiber_card
    (injective : Function.Injective label)
    (full : ∀ y, N • y = 0 → ∃ v, label v = y)
    (u : I → ZMod N) :
    Nat.card {v : I → ZMod N //
      E.project (Over.mk (fieldSpecMap K F)) (label v).1 =
      E.project (Over.mk (fieldSpecMap K F)) (label u).1} =
    Nat.card {z : Additive (T → Fˣ) // N • z = 0} := by
  have killed (v : I → ZMod N) : N • label v = 0 := by
    have hv : N • v = 0 := by
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
    rw [← map_nsmul, hv, map_zero]
  let p := E.project (Over.mk (fieldSpecMap K F))
  let f : {v : I → ZMod N // p (label v).1 = p (label u).1} →
      {z : Additive (T → Fˣ) // N • z = 0} :=
    fun v => ⟨(label v.val).2, congrArg Prod.snd (killed v.val)⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro v w h
    apply Subtype.ext
    apply injective
    refine Prod.ext (vector_project_injective E (NeZero.ne N) ?_ (v.property.trans w.property.symm)) ?_
    · exact congrArg Prod.fst ((killed v.val).trans (killed w.val).symm)
    · exact congrArg Subtype.val h
  · intro z
    have hz : N • (label u).1 = 0 := congrArg Prod.fst (killed u)
    obtain ⟨v, hv⟩ := full ((label u).1, z.val) (Prod.ext hz z.property)
    refine ⟨⟨v, by rw [hv]⟩, ?_⟩
    exact Subtype.ext (congrArg Prod.snd hv)

end Q484.Mixed



import Q484.Main.ReceivingBound
import Q484.Local.ReceivingLabels

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {I K L : Type} [Field K] [NumberField K] [Fintype I] {A : AbelianVariety K}
    [NontriviallyNormedField L] [CharZero L] [IsAlgClosed L] [CompleteSpace L] [Algebra K L]
    (E : VectorExtension A) (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]

/-- The bound is independent of the division field and of the prolongation.
The very same excluded set works for the torsion term and the marked term. -/
theorem receiving_count (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) :
    ∃ C : ℕ, ∀ (N : ℕ) [NeZero N] {d : ℕ} {D : Type} [Field D] [Algebra K D]
      (c : ℝ) (v : Fin d → L) (exp : (Fin d → L) → E.ambientPoints L)
      (σ : D →ₐ[K] L) (Q : E.ambientPoints D)
      (label : (Fin d → ZMod N) →+ E.ambientPoints D) (b : Fin d → ZMod N),
      Function.Injective label →
      (∀ (T : E.ambientPoints L), N • T = 0 →
        inChart ((projectAmbient E L T).toMul.left ≫ f) i →
        separatedAt E f i c T ∧ ∀ j : ℕ,
          separatedAt E f i c (T + exp (((j : L) / (N : L)) • v))) →
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q + label x) =
        receivingPoints E σ (label (x + j • b)) + exp (((j : L) / (N : L)) • v)) →
      ∀ j : ℕ, ∃ B : Finset (Fin d → ZMod N), B.card ≤ C * N^(2*(g-1)) ∧
        ∀ x ∉ B, separatedAt E f i c (receivingPoints E σ (label (x + j • b))) ∧
          separatedAt E f i c (receivingPoints E σ (j • Q + label x)) := by
  obtain ⟨C,hC⟩ := receivingLabels fw A f i hn g hg hdim
  refine ⟨C,?_⟩
  intro N inst d D _ _ c v exp σ Q label b hi good split j
  let y := receivingPoints E σ (label (j • b))
  have hy : N • E.project (Over.mk (fieldSpecMap K L)) y = 0 := by
    unfold y
    rw [← map_nsmul, ← map_nsmul, kummer_label_torsion, map_zero, map_zero]
  refine ⟨_,hC N E label σ y hi hy,?_⟩
  intro x hx
  apply receiving_rows_separated E f i c v exp good σ Q label b split j x
  by_contra h
  apply hx
  letI : DecidableEq (Fin d) := fun a b => Classical.propDecidable (a = b)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  unfold receivingTranslate y
  rw [add_comm, ← map_add, ← map_add]
  exact h

end
end Q484.Main


import Q484.Division.ReceivingSplit
import Q484.Division.Rows
import Q484.Main.SmallMark

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Main
open Q484.Geometry Q484.Division Q484.Readout

variable {K Ω L : Type} [Field K] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K Ω]
    [Algebra K L] [Algebra Ω L] [IsScalarTower K Ω L]
    {A : AbelianVariety K} (E : VectorExtension A) {d N : ℕ}
set_option maxHeartbeats 1400000

/-- At a receiving embedding the relabelling is a translation on each
torsion grid, with the same offset multiplied by the row index. -/
theorem receiving_translation (hM : A.MilneFiniteFlat) (hN : 0 < N)
    (P : E.points) (v : Fin d → L) (exp : (Fin d → L) → E.ambientPoints L)
    (hz : N • exp ((N : L)⁻¹ • v) = restrictPoints E.total (fieldPointArrow K L) P)
    (hs : ∀ j : ℕ, exp (((j : L) / (N : L)) • v) = j • exp ((N : L)⁻¹ • v))
    (D : IntermediateField K Ω) (Q₀ : fieldRows E.total Ω) (hd : D = levelField N Q₀)
    (Q : fieldRows E.total D)
    (label : (Fin d → ZMod N) →+ fieldRows E.total D)
    (hQ : N • towerPoints K D Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) P)
    (hi : Function.Injective label)
    (ho : ∀ a : fieldRows E.total D, N • a = 0 → ∃ x, label x = a)
    (σ : D →ₐ[K] L) :
    ∃ b : Fin d → ZMod N,
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q + label x) =
        receivingPoints E σ (label (x + j • b)) + exp (((j : L) / (N : L)) • v)) ∧
      ∀ (j : ℕ) (Y : E.ambientPoints L),
        N • Y = j • restrictPoints E.total (fieldPointArrow K L) P →
        ∃! x, Y = receivingPoints E σ (label x) + exp (((j : L) / (N : L)) • v) := by
  have avail : ∀ y : E.ambientPoints Ω, N • y = 0 →
      ∃ a : E.ambientPoints D, towerPoints K D Ω E.total a = y := by
    rw [hd]
    exact torsion_descends_to_level N Q₀
  obtain ⟨⟨b,hb,_⟩,allRows⟩ :=
    receiving_rows E Ω hM hN avail label hi ho σ P Q hQ _ hz
  refine ⟨b,fun j => (Equiv.addRight (j • b)).bijective,?_,?_⟩
  · intro j x
    rw [map_add, map_nsmul, map_add label, map_nsmul label, map_add, map_nsmul, hb,
      smul_sub, hs]
    abel
  · intro j Y hY
    rw [hs]
    obtain ⟨x,hx,uniq⟩ := allRows j Y hY
    exact ⟨x,(eq_sub_iff_add_eq.mp hx).symm,fun y hy => uniq y (eq_sub_iff_add_eq.mpr hy.symm)⟩

end Q484.Main

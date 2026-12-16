import Q484.Mixed.VectorTower
import Q484.Geometry.SmallChart

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
open Q484.Geometry Q484.Readout

/-- Project a complete finite torsion grid to the vector extension and,
when a torus coordinate exists, evaluate the constant torus tuples there. -/
theorem avail_components {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (T : Type) {Ω I : Type} [Field Ω] [Algebra K Ω]
    [Fintype I] (D : IntermediateField K Ω) {N : ℕ} [NeZero N]
    (label : (I → ZMod N) →+ vectorPoints E T D)
    (full : ∀ y : vectorPoints E T Ω, N • y = 0 →
      ∃ x, vectorTower E T D Ω (label x) = y) :
    Finite {b : E.ambientPoints Ω // N • b = 0} ∧
    (∀ b : E.ambientPoints Ω, N • b = 0 →
      ∃ a : E.ambientPoints D, towerPoints K D Ω E.total a = b) ∧
    (Nonempty T → ∀ b : Ω, b ^ N = 1 → ∃ a : D, algebraMap D Ω a = b) := by
  classical
  have lift (b : {b : E.ambientPoints Ω // N • b = 0}) :
      ∃ x, towerPoints K D Ω E.total (label x).1 = b.val := by
    obtain ⟨x, hx⟩ := full (b.val, 0) (Prod.ext b.property (smul_zero N))
    exact ⟨x, congrArg Prod.fst hx⟩
  choose f hf using lift
  refine ⟨Finite.of_injective f ?_, ?_, ?_⟩
  · intro b c h
    apply Subtype.ext
    rw [← hf b, ← hf c, h]
  · intro b hb
    exact ⟨(label (f ⟨b, hb⟩)).1, hf ⟨b, hb⟩⟩
  · rintro ⟨i⟩ b hb
    have hb0 : b ≠ 0 := by
      intro h
      rw [h, zero_pow (NeZero.ne N)] at hb
      exact zero_ne_one hb
    let z : Ωˣ := Units.mk0 b hb0
    have hz : z ^ N = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      exact hb
    let t : Additive (T → Ωˣ) := Additive.ofMul (fun _ => z)
    have ht : N • t = 0 := by
      apply Additive.toMul.injective
      funext j
      exact hz
    obtain ⟨x, hx⟩ := full (0, t) (Prod.ext (smul_zero N) ht)
    exact ⟨((label x).2.toMul i : D), congrArg
      (fun y : vectorPoints E T Ω => (y.2.toMul i : Ω)) hx⟩

end Q484.Mixed

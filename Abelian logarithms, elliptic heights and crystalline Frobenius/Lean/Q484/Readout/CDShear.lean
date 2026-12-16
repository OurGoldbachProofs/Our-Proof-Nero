import Q484.Readout.CDProject
import Q484.Readout.CDReduce
import Q484.Readout.SchemeGrid
import Q484.Readout.IntegerReduction
import Q484.Mixed.VectorKernel

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry Q484.Mixed Q484.Main

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [CharZero Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Normal K L]
    {A : AbelianVariety K} {Idx : Type} [Fintype Idx] [DecidableEq Idx]

theorem cd_finite_shear (E : VectorExtension A) (N c : ℕ) [NeZero N] (hc : 0 < c)
    (R : E.points) (Q : fieldRows E.total L)
    (hQ : N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) R)
    (label : (Idx → ZMod N) →+ fieldRows E.total L)
    (endos : Set (productPoints A Unit Ω →+ productPoints A Unit Ω))
    (dense : ∀ f ∈ endos, f (A.extend Ω (E.project (fieldSource K) R), 0) = 0 →
      ∀ a : A.pointsOver Ω, f (a,0) = 0)
    (proj : cdSecondProjection ∈ endos)
    (lower : CDLower A (E.project (fieldSource K) R)
      (E.project _ (towerPoints K L Ω E.total Q)) N c endos)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : c + 1 ≤ ℓ) (hd : ℓ ∣ N) (u : Idx → ZMod ℓ) :
    ∃ τ : L ≃ₐ[K] L, ∃ v : Idx → ZMod N,
      (fun j => ZMod.castHom hd (ZMod ℓ) (v j)) = u ∧
      ∀ (x : ℕ) (w : Idx → ZMod N) (S : Idx → Idx → ZMod N),
        τ • (x • Q + label w) = x • Q + label (w + x • v) ∧
        (∀ j, τ • label (S j) = label (S j)) ∧
        ∀ (k : ℕ) (b : Idx → ℤ), (∀ j, (b j : ZMod ℓ) = u j) →
          (intTensorShear k b).map (Int.castRingHom (ZMod ℓ)) *ᵥ
            pureCoordinates k (residueRow hd x w S) =
          pureCoordinates k (residueRow hd x (w + x • v) S) := by
  let j := towerPoints K L Ω E.total
  let π := E.project (Over.mk (fieldSpecMap K Ω))
  have hπ (σ : Ω ≃ₐ[K] Ω) (y : fieldRows E.total Ω) : π (σ • y) = σ • π y :=
    congrArg Additive.ofMul (Category.assoc (galoisArrow σ) y.toMul E.projection)
  have hdiv : N • π (j Q) = A.extend Ω (E.project (fieldSource K) R) := by
    rw [← map_nsmul, show N • j Q = _ from hQ]
    exact congrArg Additive.ofMul (Category.assoc (fieldPointArrow K Ω) R.toMul E.projection)
  obtain ⟨a, ha⟩ := cd_reduce hc (Fact.out : ℓ.Prime) hℓ hd u
  have tors (w : Idx → ZMod N) : N • j (label w) = 0 := by
    rw [← map_nsmul, kummer_label_torsion label, map_zero]
  obtain ⟨σ, fixed, move⟩ := cd_project A _ _ N c hdiv endos dense proj lower
    (π (j (label a))) (by rw [← map_nsmul, tors, map_zero])
  have hj := towerPoints_injective K L Ω E.total
  have stable : ∀ y : fieldRows E.total L, N • y = 0 → σ.restrictNormal L • y = y := by
    intro y hy
    apply hj
    rw [towerPoints_commutes]
    have ht : N • j y = 0 := by rw [← map_nsmul, hy, map_zero]
    apply vector_project_injective E (NeZero.ne N)
    · change N • (σ • j y) = N • j y
      rw [smul_comm N σ, ht, smul_zero]
    · change π (σ • j y) = π (j y)
      rw [hπ, fixed _ (by rw [← map_nsmul, ht, map_zero])]
  have shift : σ.restrictNormal L • Q - Q = label (c • a) := by
    apply sub_eq_iff_eq_add.mpr
    apply hj
    rw [towerPoints_commutes, map_add, add_comm]
    apply vector_project_injective E (NeZero.ne N)
    · change N • (σ • j Q) = N • (j Q + j (label (c • a)))
      rw [smul_comm N σ, smul_add, tors, add_zero, show N • j Q = _ from hQ,
        smul_extendPoints]
    · change π (σ • j Q) = π (j Q + j (label (c • a)))
      rw [hπ, move, map_add, map_nsmul, map_nsmul, map_nsmul]
  refine ⟨σ.restrictNormal L, c • a, ha, ?_⟩
  intro x w S
  obtain ⟨row, cols⟩ := kummer_row_action _ Q label stable shift x w S
  refine ⟨row, cols, ?_⟩
  intro k b hb
  rw [intTensorShear_mod_pure, residueRow_shear hd ha, show (fun j => (b j : ZMod ℓ)) = u from funext hb]

end Q484.Readout


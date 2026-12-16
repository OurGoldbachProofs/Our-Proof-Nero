import Q484.Readout.CDOrdered
import Q484.Readout.CDDenseValues
import Q484.Readout.DivisionFixed

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Mixed Q484.Main

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}

/-- Checcoli–Dill, Theorem 17, lower inclusion for the single marked
point (R,1) on A × Gm. The constant is Δ times the exponent b of the
division-closure quotient, independent of the level and the division point. -/
def CD17 (A : AbelianVariety K) (R : A.points) (Ω : Type) [Field Ω] [Algebra K Ω] : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∀ Q : A.pointsOver Ω,
    CDLower A R Q N c (cdEndos A Ω)

include ac nf in
theorem cd_all_levels (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω) :
    ∃ c : ℕ, 0 < c ∧
    ∀ (L : Type) [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]
      [Normal K L] [FiniteDimensional K L]
      (Idx : Type) [Fintype Idx] [DecidableEq Idx] (N : ℕ) [NeZero N]
      (Q : fieldRows E.total L)
      (hQ : N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) R)
      (label : (Idx → ZMod N) →+ fieldRows E.total L)
      (hinj : Function.Injective label)
      (honto : ∀ t : fieldRows E.total L, N • t = 0 → ∃ v, label v = t)
      (ℓ : ℕ) [Fact ℓ.Prime], c + 1 ≤ ℓ → ∀ (hd : ℓ ∣ N) (b : Idx → ℤ),
      ∃ τ : L ≃ₐ[K] L, ∀ (k : ℕ) (z : (Fin k → Letter Idx) → ZMod ℓ),
        galOrdered hd label hinj honto Q (divisionFixed E N R Q hQ) k τ z =
          ((intTensorShear k b).map (Int.castRingHom (ZMod ℓ))).mulVec z := by
  obtain ⟨c, hc, lower⟩ := cd
  refine ⟨c, hc, ?_⟩
  intro L _ _ _ _ _ _ Idx _ _ N _ Q hQ label hinj honto ℓ _ hℓ hd b
  exact cd_ordered_shear E N c hc R Q hQ (divisionFixed E N R Q hQ)
    label hinj honto (cdEndos A Ω) (cd_dense_values A _ hdense)
    (cdSecondProjection_mem A Ω) (lower N (Nat.pos_of_ne_zero (NeZero.ne N)) _) ℓ hℓ hd b

end Q484.Readout


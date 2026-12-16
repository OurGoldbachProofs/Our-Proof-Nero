import Q484.Readout.CDShear
import Q484.Readout.GaloisOrdered

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Mixed Q484.Main

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [CharZero Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Normal K L]
    {A : AbelianVariety K} {Idx : Type} [Fintype Idx] [DecidableEq Idx]

theorem cd_ordered_shear (E : VectorExtension A) (N c : ℕ) [NeZero N] (hc : 0 < c)
    (R : E.points) (Q : fieldRows E.total L)
    (hQ : N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) R)
    (hfix : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (label : (Idx → ZMod N) →+ fieldRows E.total L)
    (hinj : Function.Injective label)
    (honto : ∀ t : fieldRows E.total L, N • t = 0 → ∃ v, label v = t)
    (endos : Set (productPoints A Unit Ω →+ productPoints A Unit Ω))
    (dense : ∀ f ∈ endos, f (A.extend Ω (E.project (fieldSource K) R), 0) = 0 →
      ∀ a : A.pointsOver Ω, f (a,0) = 0)
    (proj : cdSecondProjection ∈ endos)
    (lower : CDLower A (E.project (fieldSource K) R)
      (E.project _ (towerPoints K L Ω E.total Q)) N c endos)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : c + 1 ≤ ℓ) (hd : ℓ ∣ N) (b : Idx → ℤ) :
    ∃ τ : L ≃ₐ[K] L, ∀ (k : ℕ) (z : (Fin k → Letter Idx) → ZMod ℓ),
      galOrdered hd label hinj honto Q hfix k τ z =
        ((intTensorShear k b).map (Int.castRingHom (ZMod ℓ))).mulVec z := by
  obtain ⟨τ,v,red,h⟩ := cd_finite_shear E N c hc R Q hQ label endos dense proj lower
    ℓ hℓ hd (fun i => (b i : ZMod ℓ))
  have hfixed (w : Idx → ZMod N) : τ • label w = label w := by
    by_cases hi : Nonempty Idx
    · exact (h 0 0 (fun _ => w)).2.1 hi.some
    · have hw : w = 0 := funext fun i => (hi ⟨i⟩).elim
      rw [hw, map_zero, smul_zero]
  have hm : τ • Q - Q = label v := by
    have hrow := (h 1 0 0).1
    simp only [one_smul, map_zero, add_zero, zero_add] at hrow
    rw [hrow, add_sub_cancel_left]
  exact ⟨τ, galOrdered_shear hd label hinj honto Q hfix τ v hfixed hm b red⟩

end Q484.Readout

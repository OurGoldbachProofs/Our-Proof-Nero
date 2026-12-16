import Q484.Crystal.RationalDescent
import Q484.Crystal.Anchor

namespace Q484.JointCrystal
open MvPolynomial Q484.Crystal
noncomputable section
variable {ι K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F] [Algebra F K]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]

def integerTests (m : ι → K) (B : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∀ p : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) ℚ,
    ∀ (n : ι → ℤ) (z : Fin 5 → ℤ),
    aeval (markedEntries (fun i => (n i : ℂ)) (fiveShears (fun i => (z i : ℂ)))) p ≠ 0 →
    aeval (markedEntries m B) p ≠ 0

theorem kernel_iff {m : ι → K} {B : Matrix (Fin 2) (Fin 2) K}
    (hB : B.det = 1) (test : integerTests m B)
    (p : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) F) :
    aeval (markedEntries m B) p = 0 ↔
      ∀ (n : ι → K) (T : Matrix (Fin 2) (Fin 2) K), T.det = 1 →
        aeval (markedEntries n T) p = 0 := by
  refine ⟨fun hp n T ht => ?_, fun h => h m B hB⟩
  obtain ⟨z,rfl⟩ := fiveShears_surj T ht
  refine rationalSample_extend F m B hB ?_ p hp n z
  intro q hq u v
  by_contra hn
  obtain ⟨a,b,hab⟩ := integralShearAnchor (K := K) q ⟨u,v,hn⟩
  exact test q a b hab hq

end
end Q484.JointCrystal

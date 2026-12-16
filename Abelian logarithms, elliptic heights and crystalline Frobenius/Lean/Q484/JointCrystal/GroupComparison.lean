import Q484.JointCrystal.StoppedComparison
import Q484.JointCrystal.MarkStablePrimes
import Q484.JointCrystal.SimultaneousImage

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Readout MvPolynomial
variable {I K F : Type} [LinearOrder I] [Fintype I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  [Field K] [CharZero K] [Field F] [CharZero F] [Algebra F K]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]

def groupReduction (e : ℤ) (k : ℕ) (E : Set (FrameWord I (PairIndex I) k → ℤ))
    (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, ∀ [Fact p.Prime], Nonempty (GroupAt E p e)

theorem physical_of_group (e : ℤ)
    (mp : MarkIndex I (PairIndex I) → K) (B : Matrix (Fin 2) (Fin 2) K)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (x : Col I (PairIndex I) → ℂ)
    (he : U.det = V.det) (hu : U.det ≠ 0)
    (hx : ∀ t, pureColumn t → x t = unmarkedColumns V U t)
    (cmp : StoppedComparison (groupReduction e) mp B U x) : PhysicalByDegree mp B U := by
  refine physical_of_stopped (groupReduction e) (fun a : PairIndex I => a.val.1)
    (fun a => a.val.2) (e : ℂ) mp B U V x he hu hx ?_ cmp
  intro k
  obtain ⟨q,hq⟩ := marksStable_of_primes (fun a : PairIndex I => a.val.1)
    (fun a => a.val.2) e k
  refine ⟨Fintype.card (MarkWord I (PairIndex I) k) + 1,q,?_⟩
  intro E S l hf hp hc hact
  constructor
  · apply hq E l S hp hf (by rwa [add_comm, mul_comm l])
    intro p h inst
    obtain ⟨g⟩ := hact p h
    exact g.mark
  · intro p h inst
    obtain ⟨g⟩ := hact p h
    exact g.pure

theorem group_consequences [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) F) (mp : MarkIndex I (PairIndex I) → K)
    (B T : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (ht : T = B⁻¹ * A.map (algebraMap F K) * B)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (e : ℤ) (U V : Matrix (Fin 2) (Fin 2) ℂ) (x : Col I (PairIndex I) → ℂ)
    (he : U.det = V.det) (hu : U.det ≠ 0)
    (hx : ∀ t, pureColumn t → x t = unmarkedColumns V U t)
    (cmp : StoppedComparison (groupReduction e) mp B U x) :
    RingHom.ker (aeval (markedEntries mp B) :
      MvPolynomial (MarkIndex I (PairIndex I) ⊕ (Fin 2 × Fin 2)) F →ₐ[F] K).toRingHom =
      Ideal.span {detRelation (MarkIndex I (PairIndex I)) F} ∧
    KatzOrbit F T ∧
    AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) mp :=
  comparison_consequences_by_degree A mp B T hb ht hsep U hu
    (physical_of_group e mp B U V x he hu hx cmp)

end Q484.JointCrystal


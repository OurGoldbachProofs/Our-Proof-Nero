import Q484.Smooth.GlobalJointInverse
import Q484.Smooth.GlobalPassiveInverse
import Q484.Quant.Galois
import Q484.Readout.ConjugateTower

namespace Q484.MovingCompare
open Q484.Smooth Q484.Quant Q484.Readout

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000

theorem orbit_register_inverse {R G K Q P W I T : Type} [Fintype R] [DecidableEq R]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [CharZero K]
    [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    {N d H : ℕ} [NeZero N] (τ : K →+* ℂ) (J : ℕ)
    (χ : G → G →* Kˣ) (hχ : Function.Injective χ)
    (M D : Matrix (Fin d) (Fin d) ℂ) (q : R → G → Fin d → ZMod N)
    (hDM : D * M = 1)
    (fr : T → W × I ≃ (R → JetIndex d J × G))
    (row : (Q × (R → JetIndex d J × G)) × P ≃ Fin H)
    (idx : I × ((Q × W) × P) ≃ Fin H) :
    let U := jointMatrix (fun r => simplexSampleU τ χ J M (q r))
    let V := jointMatrix (fun r => simplexSampleD τ χ J D (q r))
    let C := fun t => globalPassiveCore (fr t) row idx U
    let A := fun t => (globalPassiveCore (fr t) row idx V.transpose).transpose
    (∀ t, C t * A t = 1) ∧ (∀ t, A t * C t = 1) := by
  intro U V C A
  have h : U * V = 1 :=
    globalJointInverse τ J (fun _ => χ) (fun _ => hχ) (fun _ => M) (fun _ => D) q (fun _ => hDM)
  exact ⟨fun t => (globalCore_inverse (fr t) row idx U V h).1,
    fun t => (globalCore_inverse (fr t) row idx U V h).2⟩

theorem orbit_register_embedding (K L Ω : Type) [Field K] [Field L] [Field Ω]
    [NumberField K] [NumberField L] [Algebra K L] [IsScalarTower ℚ K L]
    [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (ii : K) (hi : algebraMap K ℂ ii = Complex.I) :
    let τ := (conjugateEmbedding K L Ω 1).restrictScalars ℚ
    τ (algebraMap K L ii) = Complex.I ∧
      ∀ g : L ≃ₐ[K] L, (orbitEmbedding τ g).toRingHom =
        (conjugateEmbedding K L Ω g).toRingHom := by
  intro τ
  exact ⟨((conjugateEmbedding K L Ω 1).commutes ii).trans hi, fun _ => rfl⟩

end Q484.MovingCompare

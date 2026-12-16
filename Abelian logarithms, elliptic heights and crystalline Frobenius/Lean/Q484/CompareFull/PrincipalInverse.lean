import Q484.Smooth.GlobalJointInverse
import Q484.Smooth.GlobalPassiveInverse

namespace Q484.CompareFull
open Q484.Smooth

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000

theorem principalInverse {k : ℕ} {β G K Q P W I T : Type} [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [CharZero K]
    [DecidableEq Q] [DecidableEq P]
    {N d H : ℕ} [NeZero N] (τ : K →+* ℂ) (J : ℕ)
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (M D : Fin k → Matrix (Fin d) (Fin d) ℂ) (q : Fin k × β → G → Fin d → ZMod N)
    (hDM : ∀ a, D a * M a = 1)
    (fr : T → W × I ≃ (Fin k × β → JetIndex d J × G))
    (row : (Q × (Fin k × β → JetIndex d J × G)) × P ≃ Fin H)
    (idx : I × ((Q × W) × P) ≃ Fin H) :
    let U := jointMatrix (fun r => simplexSampleU τ (χ r) J (M r.1) (q r))
    let V := jointMatrix (fun r => simplexSampleD τ (χ r) J (D r.1) (q r))
    let C := fun t => globalPassiveCore (fr t) row idx U
    let A := fun t => (globalPassiveCore (fr t) row idx V.transpose).transpose
    (∀ t, C t * A t = 1) ∧ (∀ t, A t * C t = 1) := by
  intro U V C A
  by_cases hH : Nonempty (Fin H)
  · obtain ⟨i⟩ := hH
    letI : Fintype Q := Fintype.ofInjective
      (fun y : Q => row ((y,(row.symm i).1.2),(row.symm i).2))
      (fun _ _ he => congrArg (fun z => z.1.1) (row.injective he))
    letI : Fintype P := Fintype.ofInjective
      (fun p : P => row ((row.symm i).1,p))
      (fun _ _ he => congrArg Prod.snd (row.injective he))
    have h : U * V = 1 :=
      globalJointInverse τ J χ hχ (fun a => M a.1) (fun a => D a.1) q (fun a => hDM a.1)
    exact ⟨fun t => (globalCore_inverse (fr t) row idx U V h).1,
      fun t => (globalCore_inverse (fr t) row idx U V h).2⟩
  · constructor <;> intro t <;> ext i j <;> exact (hH ⟨i⟩).elim

#print axioms principalInverse
end Q484.CompareFull

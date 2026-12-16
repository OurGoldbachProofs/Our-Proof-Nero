import Q484.Smooth.PhysicalPhase

namespace Q484.Compression
open Q484.Smooth

variable {k N : ℕ} {W A E V : Type*}

def signedFrequency (G B : W → A → Fin k → ℤ) (s : Finset (Fin k))
    (i : Fin k → Fin N) (w : W) (a : A) : ℤ :=
  (-1 : ℤ) ^ (k - s.card) * ∏ j, ((i j).val * G w a j + B w a j)

variable [Fintype A] [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    (l : W → A → Fin k → (E →ₗ[ℂ] ℂ)) (v : W → A → V)
    (b g : W → Fin k → E) (G B : W → A → Fin k → ℤ)
    (hg : ∀ w a j, l w a j (g w j) = (G w a j : ℂ))
    (hb : ∀ w a j, l w a j (b w j) = (B w a j : ℂ))

include hg hb

theorem physical_signed_phase (s : Finset (Fin k)) (i : Fin k → Fin N) (w : W) :
    signedPhase (fun x w =>
      ∑ a, (∏ j, (x j * l w a j (g w j) + l w a j (b w j))) • v w a)
      s (fun r => (i r).val) w =
      ∑ a, (signedFrequency G B s i w a : ℂ) • v w a := by
  simp only [signedPhase, Pi.smul_apply, Fintype.card_fin, Finset.smul_sum, hg, hb]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul]
  unfold signedFrequency
  push_cast
  rfl

theorem physical_signed_alphabet {Y : Type*} [DecidableEq Y] [Fintype Y]
    (N : ℕ) [NeZero N] (T : (W → V) → Matrix Y Y ℂ) :
    selectionAlphabet N Finset.univ (physicalCoefficient l v b g) T =
      blockAlphabet N (fun s : Finset (Fin k) => fun i =>
        T (fun w => ∑ a, (signedFrequency G B s i w a : ℂ) • v w a)) := by
  rw [physicalAlphabet]
  apply congrArg (blockAlphabet N)
  funext s i
  exact congrArg T (funext (physical_signed_phase l v b g G B hg hb s i))

end Q484.Compression

import Q484.Readout.WordDenominator
import Q484.Smooth.StationDen

namespace Q484.Readout
open Q484.Smooth
open scoped NumberField

variable {K R F σ : Type} [Field K] [CommRing R] [Algebra K R] [Field F] [NumberField F]

inductive IdealFlow {K : Type} [Field K] [Algebra K R] (X : σ → R) (ev : R →+* F) (I : Ideal (𝓞 F)) :
    R → Ideal (𝓞 F) → Prop
  | scalar (a : K) {J : Ideal (𝓞 F)} (h : IdealClears J (ev (algebraMap K R a))) :
      IdealFlow (K := K) X ev I (algebraMap K R a) J
  | gen (i : σ) : IdealFlow (K := K) X ev I (X i) I
  | add {a b : R} {J : Ideal (𝓞 F)} (ha : IdealFlow (K := K) X ev I a J)
      (hb : IdealFlow (K := K) X ev I b J) : IdealFlow (K := K) X ev I (a + b) J
  | mul {a b : R} {J H : Ideal (𝓞 F)} (ha : IdealFlow (K := K) X ev I a J)
      (hb : IdealFlow (K := K) X ev I b H) : IdealFlow (K := K) X ev I (a * b) (J * H)
  | restrict {a : R} {J H : Ideal (𝓞 F)} (h : IdealFlow (K := K) X ev I a J)
      (hle : H ≤ J) : IdealFlow (K := K) X ev I a H

variable {X : σ → R} {ev : R →+* F} {I J H : Ideal (𝓞 F)} {a : R}

theorem IdealFlow.eval (h : IdealFlow (K := K) X ev I a J)
    (hx : ∀ i, IdealClears I (ev (X i))) : IdealClears J (ev a) := by
  induction h with
  | scalar _ h => exact h
  | gen i => exact hx i
  | add _ _ ha hb => rw [map_add]; exact ha.add hb
  | mul _ _ ha hb => rw [map_mul]; exact ha.mul hb
  | restrict _ h ih => exact ih.restrict h

theorem IdealFlow.deriv (h : IdealFlow (K := K) X ev I a J) (D : Derivation K R R)
    (hd : ∀ i, IdealFlow (K := K) X ev I (D (X i)) (I * H)) :
    IdealFlow (K := K) X ev I (D a) (J * H) := by
  induction h with
  | @scalar a P _ =>
    rw [D.map_algebraMap]
    simpa only [map_zero] using
      (IdealFlow.scalar (X := X) (ev := ev) (I := I) (0 : K) (J := P * H)
        (by intro x _; exact ⟨0, by simp⟩))
  | gen i => exact hd i
  | add _ _ ha hb => rw [map_add]; exact ha.add hb
  | @mul a b J P ha hb ia ib =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    apply IdealFlow.add
    · simpa only [mul_assoc] using ha.mul ib
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hb.mul ia
  | restrict _ h ih => exact ih.restrict (Ideal.mul_mono h le_rfl)

theorem IdealFlow.word {d n : ℕ} (h : IdealFlow (K := K) X ev I a J)
    (D : Fin d → Derivation K R R)
    (hd : ∀ i j, IdealFlow (K := K) X ev I (D i (X j)) (I * H)) (b : Fin n → Fin d) :
    IdealFlow (K := K) X ev I (wordDeriv (fun i => D i) b a) (J * H ^ n) := by
  induction n generalizing a J with
  | zero => simpa only [wordDeriv, pow_zero, mul_one] using h
  | succ n ih =>
    rw [wordDeriv, pow_succ', ← mul_assoc]
    exact ih (h.deriv (D (b 0)) (hd (b 0))) (Fin.tail b)

end Q484.Readout


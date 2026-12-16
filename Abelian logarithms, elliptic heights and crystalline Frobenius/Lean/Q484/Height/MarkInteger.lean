import Q484.Height.MarkTensor

namespace Q484.Height
open Q484.Crystal Matrix

variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

def markIntegerAct (fst snd : J → I) (e n : ℤ) (b : MarkIndex I J → ℤ)
    (w : Col I J → ℤ) : Col I J → ℤ
  | .log i t => n * (w (.log i t) - w .scalar * b (.inl (i,t)))
  | .center j => n * (w (.center j) +
      e * (w (.log (fst j) 0) * b (.inl (snd j,1)) -
        w (.log (fst j) 1) * b (.inl (snd j,0)))) - w .scalar * b (.inr j)
  | a => n * w a

theorem markMatrix_integer (fst snd : J → I) (e n : ℤ) (hn : n ≠ 0)
    (b : MarkIndex I J → ℤ) :
    ∃ A : Matrix (Col I J) (Col I J) ℤ, A.map (Int.castRingHom ℂ) =
      (n:ℂ) • markMatrix fst snd (e:ℂ) (n:ℂ)
        (fun i => ((b (.inl (i,0)) : ℂ), (b (.inl (i,1)) : ℂ)))
        (fun j => (b (.inr j) : ℂ)) := by
  refine ⟨Matrix.of (fun a y => markIntegerAct fst snd e n b (Pi.single y 1) a), ?_⟩
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have cast_single (y a : Col I J) :
      ((Pi.single y 1 : Col I J → ℤ) a : ℂ) = (Pi.single y 1 : Col I J → ℂ) a := by
    simp [Pi.single_apply]
  ext a y
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, markMatrix,
    LinearMap.toMatrix'_apply]
  cases a with
  | log i t => fin_cases t <;> simp [markIntegerAct, markLinear, markAct, cast_single]
  | center j =>
    simp [markIntegerAct, markLinear, markAct, cast_single]
    field_simp <;> ring
  | scalar => simp [markIntegerAct, markLinear, markAct, cast_single]
  | fixed => simp [markIntegerAct, markLinear, markAct, cast_single]
  | moving => simp [markIntegerAct, markLinear, markAct, cast_single]

end Q484.Height

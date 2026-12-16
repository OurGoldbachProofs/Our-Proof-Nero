import Q484.Height.MarkInteger

namespace Q484.Height
open Q484.Crystal Q484.Readout Matrix

noncomputable section
variable {I J : Type} {K : Type*} [Field K]

def markFieldAct (fst snd : J → I) (e n : K) (u : I → K × K) (c : J → K)
    (w : Col I J → K) : Col I J → K
  | .log i a => w (.log i a) - w .scalar * (if a = 0 then (u i).1 else (u i).2)
  | .center j => w (.center j) +
      e * (w (.log (fst j) 0) * (u (snd j)).2 - w (.log (fst j) 1) * (u (snd j)).1)
      - w .scalar * c j / n
  | .scalar => w .scalar
  | .fixed a b => w (.fixed a b)
  | .moving a b => w (.moving a b)

def markFieldLinear (fst snd : J → I) (e n : K) (u : I → K × K) (c : J → K) :
    (Col I J → K) →ₗ[K] (Col I J → K) where
  toFun := markFieldAct fst snd e n u c
  map_add' v w := by
    funext t
    cases t <;> simp only [markFieldAct, Pi.add_apply] <;> ring
  map_smul' a v := by
    funext t
    cases t <;> simp only [markFieldAct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

variable [Fintype (Col I J)] [DecidableEq (Col I J)]

def markFieldMatrix (fst snd : J → I) (e n : K) (u : I → K × K) (c : J → K) :
    Matrix (Col I J) (Col I J) K :=
  LinearMap.toMatrix' (markFieldLinear fst snd e n u c)

theorem markFieldMatrix_mulVec (fst snd : J → I) (e n : K) (u : I → K × K) (c : J → K)
    (w : Col I J → K) :
    markFieldMatrix fst snd e n u c *ᵥ w = markFieldAct fst snd e n u c w := by
  rw [markFieldMatrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem markFieldMatrix_complex (fst snd : J → I) (e n : ℂ) (u : I → ℂ × ℂ) (c : J → ℂ) :
    markFieldMatrix fst snd e n u c = markMatrix fst snd e n u c := by
  ext a y
  rw [markFieldMatrix, markMatrix, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  cases a <;> rfl

theorem markFieldMatrix_integer (K : Type*) [Field K] (fst snd : J → I)
    (e n : ℤ) (hn : (n : K) ≠ 0) (b : MarkIndex I J → ℤ) :
    (Matrix.of (fun a y => markIntegerAct fst snd e n b (Pi.single y 1) a)).map
      (Int.castRingHom K) = (n:K) • markFieldMatrix fst snd (e:K) (n:K)
        (fun i => ((b (.inl (i,0)) : K), (b (.inl (i,1)) : K)))
        (fun j => (b (.inr j) : K)) := by
  have cast_single (y a : Col I J) :
      ((Pi.single y 1 : Col I J → ℤ) a : K) = (Pi.single y 1 : Col I J → K) a := by
    simp [Pi.single_apply]
  ext a y
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, markFieldMatrix,
    LinearMap.toMatrix'_apply]
  cases a with
  | log i t => fin_cases t <;> simp [markIntegerAct, markFieldLinear, markFieldAct, cast_single]
  | center j =>
    simp [markIntegerAct, markFieldLinear, markFieldAct, cast_single]
    field_simp
  | scalar => simp [markIntegerAct, markFieldLinear, markFieldAct, cast_single]
  | fixed => simp [markIntegerAct, markFieldLinear, markFieldAct, cast_single]
  | moving => simp [markIntegerAct, markFieldLinear, markFieldAct, cast_single]

end
end Q484.Height


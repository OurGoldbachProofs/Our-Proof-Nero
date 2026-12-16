import Q484.Height.MarkedForms
import Q484.Readout.TensorShear

namespace Q484.Height
open Q484.Crystal Q484.Readout Matrix

noncomputable section
variable {I J : Type}

def markAct (fst snd : J → I) (e n : ℂ) (u : I → ℂ × ℂ) (c : J → ℂ)
    (w : Col I J → ℂ) : Col I J → ℂ
  | .log i a => w (.log i a) - w .scalar * (if a = 0 then (u i).1 else (u i).2)
  | .center j => w (.center j) +
      e * (w (.log (fst j) 0) * (u (snd j)).2 - w (.log (fst j) 1) * (u (snd j)).1)
      - w .scalar * c j / n
  | .scalar => w .scalar
  | .fixed a b => w (.fixed a b)
  | .moving a b => w (.moving a b)

def markLinear (fst snd : J → I) (e n : ℂ) (u : I → ℂ × ℂ) (c : J → ℂ) :
    (Col I J → ℂ) →ₗ[ℂ] (Col I J → ℂ) where
  toFun := markAct fst snd e n u c
  map_add' v w := by
    funext t
    cases t <;> simp only [markAct, Pi.add_apply] <;> ring
  map_smul' a v := by
    funext t
    cases t <;> simp only [markAct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

variable [Fintype (Col I J)] [DecidableEq (Col I J)]

def markMatrix (fst snd : J → I) (e n : ℂ) (u : I → ℂ × ℂ) (c : J → ℂ) :
    Matrix (Col I J) (Col I J) ℂ :=
  LinearMap.toMatrix' (markLinear fst snd e n u c)

theorem markMatrix_apply (fst snd : J → I) (e n : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : I → ℂ × ℂ) (z : J → ℂ) (hn : n ≠ 0) (u : I → ℂ × ℂ) (c : J → ℂ) :
    markMatrix fst snd e n u c *ᵥ markNormalized fst snd e n U v z 0 0 =
      markNormalized fst snd e n U v z u c := by
  rw [markMatrix, LinearMap.toMatrix'_mulVec]
  change markAct fst snd e n u c _ = _
  funext t
  cases t with
  | log i a =>
    fin_cases a <;> simp [markAct, markNormalized, markShift] <;> field_simp <;> ring
  | center j =>
    simp [markAct, markNormalized, markCentral, markDet, markShift]
    ring
  | scalar => rfl
  | fixed => rfl
  | moving => rfl

theorem marked_tensor_orbit (r : ℕ) (fst snd : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0) (m : MarkIndex I J → ℂ) :
    ∃ u c, pureCoordinates (2*r) (rawFrame U 1 m) =
      tensorAction (2*r) (markMatrix fst snd e n u c)
        (pureCoordinates (2*r) (markNormalized fst snd e n U v z 0 0)) := by
  obtain ⟨u,c,h⟩ := markOrbit_frame fst snd e n U v z hn hU m
  refine ⟨u,c,?_⟩
  rw [tensorAction_pure, markMatrix_apply fst snd e n U v z hn, h]

end
end Q484.Height

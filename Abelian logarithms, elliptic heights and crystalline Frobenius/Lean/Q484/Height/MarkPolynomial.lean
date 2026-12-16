import Q484.Height.MarkTensor
import Q484.Stopping.TensorAction

namespace Q484.Height
open MvPolynomial Q484.Readout Q484.Crystal Q484.Stopping
noncomputable section

variable {I J : Type} [DecidableEq (Col I J)]
variable (fst snd : J → I) (e n : ℂ)

abbrev MarkWord (I J : Type) (k : ℕ) := Fin k → Col I J

private def markEntry (a b : Col I J) : MvPolynomial (MarkIndex I J) ℂ :=
  let w := (Pi.single b 1 : Col I J → ℂ)
  match a with
  | .log i t => C (w (.log i t)) - C (w .scalar) * X (.inl (i,t))
  | .center j => C (w (.center j)) +
      C e * (C (w (.log (fst j) 0)) * X (.inl (snd j,1)) -
        C (w (.log (fst j) 1)) * X (.inl (snd j,0))) -
      C (w .scalar) * X (.inr j) * C (n⁻¹)
  | t => C (w t)

def markTensorEntry (k : ℕ) (ij : MarkWord I J k × MarkWord I J k) :
    MvPolynomial (MarkIndex I J) ℂ :=
  ∏ i, markEntry fst snd e n (ij.1 i) (ij.2 i)

variable [Fintype (Col I J)]

private theorem eval_markEntry (x : MarkIndex I J → ℂ) (a b : Col I J) :
    eval x (markEntry fst snd e n a b) =
      markMatrix fst snd e n (fun i => (x (.inl (i,0)), x (.inl (i,1))))
        (fun j => x (.inr j)) a b := by
  rw [markMatrix, LinearMap.toMatrix'_apply]
  cases a with
  | log i t => fin_cases t <;> simp [markEntry, markLinear, markAct]
  | center j => simp [markEntry, markLinear, markAct, div_eq_mul_inv]
  | scalar => simp [markEntry, markLinear, markAct]
  | fixed => simp [markEntry, markLinear, markAct]
  | moving => simp [markEntry, markLinear, markAct]

def markTensorDegree (k : ℕ) : ℕ :=
  Finset.univ.sup (fun ij : MarkWord I J k × MarkWord I J k =>
    (markTensorEntry fst snd e n k ij).totalDegree)

theorem markTensorEntry_degree (k : ℕ) (ij : MarkWord I J k × MarkWord I J k) :
    (markTensorEntry fst snd e n k ij).totalDegree ≤ markTensorDegree fst snd e n k :=
  Finset.le_sup (f := fun a : MarkWord I J k × MarkWord I J k =>
    (markTensorEntry fst snd e n k a).totalDegree) (Finset.mem_univ ij)

theorem markTensor_expansion (k : ℕ) (x : MarkIndex I J → ℂ) (v : MarkWord I J k → ℂ) :
    (∑ ij : MarkWord I J k × MarkWord I J k,
      eval x (markTensorEntry fst snd e n k ij) • tensorMatrixUnit ij v) =
      tensorAction k (markMatrix fst snd e n (fun i => (x (.inl (i,0)), x (.inl (i,1))))
        (fun j => x (.inr j))) v := by
  funext i
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  let A := markMatrix fst snd e n (fun i => (x (.inl (i,0)), x (.inl (i,1))))
    (fun j => x (.inr j))
  change _ = ∑ j : MarkWord I J k, (∏ t, A (i t) (j t)) * v j
  simp [Finset.sum_apply, tensorMatrixUnit, markTensorEntry, eval_markEntry, A]

end
end Q484.Height


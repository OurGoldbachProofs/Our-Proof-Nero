import Q484.HeightFull.ChartArgument

namespace Q484.HeightGrid
open Q484.Height Q484.Signed Q484.Crystal
noncomputable section
variable {I K : Type} [Field K] [LinearOrder I]

def fibreArgument (g : Kˣ →* Multiplicative K) (S : K → K)
    (q chi s b : I → K) (y : PairIndex I → K) (n₀ : ℕ) :
    Option (MarkIndex I (PairIndex I)) → K
  | none => 0
  | some (.inl z) => (n₀ : K) * (if z.2 = 0 then q z.1 else chi z.1 + b z.1)
  | some (.inr e) => (n₀ : K) *
      (bernardiUpperLog g (y e * S (q e.val.1) * S (q e.val.2) /
        (s e.val.2 * S (q e.val.1 + q e.val.2))) + chi e.val.2 * q e.val.1)

theorem fibreArgument_frame (g : Kˣ →* Multiplicative K) (S : K → K)
    (q chi s d : I → K) (D : PairIndex I → K) (n₀ : ℕ) (hs : ∀ i, s i ≠ 0) :
    fibreArgument g S q chi s (fun i => -(1 / s i))
      (fun e => s e.val.2 * D e / (d e.val.1 * d e.val.2)) n₀ =
    chartArgument (fun e : PairIndex I => e.val.1) (fun e => e.val.2) n₀
      (cmReceivingFrame g S q chi s d D 0) := by
  funext j
  rcases j with _ | (z|e)
  · rfl
  · simp [fibreArgument,chartArgument,cmReceivingFrame,sub_eq_add_neg]
  have cancel (a b c f h : K) (hf : f ≠ 0) :
      f * a / b * c / (f * h) = a * c / (b * h) := by
    rw [div_mul_eq_mul_div, div_div, mul_assoc f a c,
      mul_left_comm b f h, mul_div_mul_left _ _ hf]
  simp only [fibreArgument,chartArgument,cmReceivingFrame,cmCentralValue, Sum.elim_inl, Sum.elim_inr]
  rw [mul_assoc (s e.val.2 * D e / _),cancel _ _ _ _ _ (hs e.val.2),mul_assoc (D e)]
  simp
  left
  ring

end
end Q484.HeightGrid





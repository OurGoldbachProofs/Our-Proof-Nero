import Q484.Spectral.SweepChainMoment

namespace Q484.Spectral
noncomputable section

variable {Ω ι κ τ α H J H' J' : Type} [Fintype H] [Fintype J]
    [Fintype H'] [Fintype J'] [Fintype α] [DecidableEq α]
    {d : α → Type} [∀ i, Fintype (d i)]

/-- H indexes full assignments of internal wires and J indexes vertices. -/
def sweepContract (F : Ω → ι → κ → H → J → ℂ) (w : Ω) : Matrix ι κ ℂ :=
  fun x y => ∑ h, ∏ j, F w x y h j

abbrev SweepDraw (Ω : Type) (d : α → Type) :=
  Ω × (∀ i, Equiv.Perm (d i)) × (∀ i, d i → Bool)

/-- The old vertices see the active inputs and bypass, while the added
vertex sees the shuffled active inputs and the new output. -/
def sweepExtend (V : Matrix ι (∀ i, d i) ℂ)
    (F : Ω → ((∀ i, d i) × τ) → κ → H → J → ℂ)
    (w : SweepDraw Ω d) (x : ι × τ) (y : κ)
    (z : (∀ i, d i) × H) (j : Option J) : ℂ :=
  j.elim (legSign w.2.2 z.1 * V x.1 (legPerm w.2.1 z.1))
    (fun k => F w.1 (z.1, x.2) y z.2 k)

theorem sweep_eliminate (V : Matrix ι (∀ i, d i) ℂ)
    (F : Ω → ((∀ i, d i) × τ) → κ → H → J → ℂ)
    (G : SweepDraw Ω d → ι × τ → κ → H' → J' → ℂ)
    (e : ((∀ i, d i) × H) ≃ H') (v : Option J ≃ J')
    (h : ∀ w x y z j, G w x y (e z) (v j) = sweepExtend V F w x y z j) :
    sweepContract G = sweepCarry V (sweepContract F) := by
  funext w x y
  change (∑ z, ∏ j, G w x y z j) = _
  rw [← e.sum_comp (fun z => ∏ j, G w x y z j), Fintype.sum_prod_type]
  change _ = ∑ a, legSign w.2.2 a * V x.1 (legPerm w.2.1 a) *
    (∑ b, ∏ j, F w.1 (a, x.2) y b j)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← v.prod_comp (G w x y (e (a,b))), Fintype.prod_option]
  simp only [h, sweepExtend, Option.elim]

theorem sweep_extend_contract (V : Matrix ι (∀ i, d i) ℂ)
    (F : Ω → ((∀ i, d i) × τ) → κ → H → J → ℂ) :
    sweepContract (sweepExtend V F) = sweepCarry V (sweepContract F) :=
  sweep_eliminate V F _ (Equiv.refl _) (Equiv.refl _) (fun _ _ _ _ _ => rfl)

def sweepInitial (κ : Type) [DecidableEq κ] (_ : Unit) (x y : κ) (_ _ : Unit) : ℂ :=
  (1 : Matrix κ κ ℂ) x y

theorem sweep_initial_chain (κ : Type) [Fintype κ] [DecidableEq κ] (ε : ℝ) :
    SweepChain κ ε (sweepContract (sweepInitial κ)) 0 0 := by
  have he : sweepContract (sweepInitial κ) = fun _ : Unit => (1 : Matrix κ κ ℂ) := by
    funext w x y
    simp [sweepContract, sweepInitial]
  rw [he]
  exact .start

variable [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype τ]
    [∀ i, DecidableEq (d i)] [Nonempty (∀ i, d i)] {ε : ℝ} {p q : ℕ}

theorem SweepChain.eliminate {F : Ω → ((∀ i, d i) × τ) → κ → H → J → ℂ}
    (prev : SweepChain κ ε (sweepContract F) p q)
    (V : Matrix ι (∀ i, d i) ℂ) (a b : ℕ) (kind : a + b ≤ 1)
    (localBound : frobeniusSq V / (Fintype.card (∀ i, d i) : ℝ) ≤
      (ε ^ a * (1 + ε) ^ b) ^ 2)
    (G : SweepDraw Ω d → ι × τ → κ → H' → J' → ℂ)
    (e : ((∀ i, d i) × H) ≃ H') (v : Option J ≃ J')
    (h : ∀ w x y z j, G w x y (e z) (v j) = sweepExtend V F w x y z j) :
    SweepChain κ ε (sweepContract G) (p+a) (q+b) := by
  rw [sweep_eliminate V F G e v h]
  exact prev.carry V a b kind localBound

end
end Q484.Spectral

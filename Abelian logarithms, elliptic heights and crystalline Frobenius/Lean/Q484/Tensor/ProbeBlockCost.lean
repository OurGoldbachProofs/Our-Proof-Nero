import Q484.Tensor.ProbeBlock
import Q484.Spectral.PlacedMain
import Q484.Spectral.Nonnegative

namespace Q484.Tensor
open Q484.Spectral Q484.Criterion Real
noncomputable section
open scoped Classical

variable {S : Type}

private def pairBasis (D B : S → Type) : Bool → S → Type
  | false => D
  | true => B

private def pairFactors (D B : S → Type) (V : (∀ s, D s) → ℂ) (T : (∀ s, B s) → ℂ) :
    ∀ b, (∀ s, pairBasis D B b s) → ℂ
  | false => V
  | true => T

private def pairSplit (D B : S → Type) (s : S) :
    D s × B s ≃ (∀ b, pairBasis D B b s) where
  toFun x
    | false => x.1
    | true => x.2
  invFun y := (y false, y true)
  left_inv _ := rfl
  right_inv y := by funext b; cases b <;> rfl

variable [Fintype S] (G : OrdinarySystem S) (D B E : S → Type)
    [∀ s, Fintype (D s)] [∀ s, Fintype (B s)] [∀ s, Fintype (E s)]

theorem probePairValue (e : ∀ s, E s ≃ D s × B s)
    (V : (∀ s, D s) → ℂ) (T : (∀ s, B s) → ℂ) (W : (∀ s, E s) → ℂ)
    (h : ∀ x, W x = V (fun s => (e s (x s)).1) * T (fun s => (e s (x s)).2)) :
    G.value E W = G.value D V * G.value B T := by
  letI inst : ∀ b s, Fintype (pairBasis D B b s) := by
    intro b s
    cases b
    · exact inferInstanceAs (Fintype (D s))
    · exact inferInstanceAs (Fintype (B s))
  have he := G.relabel (D := E) (E := fun s => ∀ b, pairBasis D B b s)
    (fun s => (e s).trans (pairSplit D B s))
    (siteProduct (d := pairBasis D B) (pairFactors D B V T))
  rw [G.mult Bool (pairBasis D B) (pairFactors D B V T), Fintype.prod_bool, mul_comm] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine mainValueCongr G E _ _ _ _ ?_
    funext x
    rw [h x, siteProduct, Fintype.prod_bool]
    exact mul_comm _ _
  · exact congrArg₂ (· * ·) (mainValueCongr G D (inst false) _ V V rfl)
      (mainValueCongr G B (inst true) _ T T rfl)

variable (n : ℕ) (e : ∀ s, E s ≃ D s × (Fin n → B s))
    (V : (∀ s, D s) → ℂ) (T : (∀ s, B s) → ℂ) (W : (∀ s, E s) → ℂ)
    (h : ∀ x, W x = V (fun s => (e s (x s)).1) *
      sitePower n T (fun s => (e s (x s)).2))

include h in
theorem probeBlockValue :
    G.value E W = G.value D V * (G.value B T)^n := by
  rw [probePairValue G D (fun s => Fin n → B s) E e V (sitePower n T) W h, G.power]

include h in
theorem probeBlockZero (hV : V = 0) : W = 0 := by
  funext x
  simp only [h x, hV, Pi.zero_apply, zero_mul]

include h in
theorem probeBlockCost (hW : W ≠ 0) (hT : T ≠ 0) (a : ℝ) :
    a * (log (G.value E W) / log 2) =
      a * (log (G.value D V) / log 2) + n * (a * (log (G.value B T) / log 2)) := by
  have hV : V ≠ 0 := fun hv => hW (probeBlockZero D B E n e V T W h hv)
  have hv := ordinary_one_le V hV (G.value D) (G.value (fun _ => Unit))
    (G.mono _ _) G.unit
  have ht := ordinary_one_le T hT (G.value B) (G.value (fun _ => Unit))
    (G.mono _ _) G.unit
  rw [probeBlockValue G D B E n e V T W h,
    log_mul (zero_lt_one.trans_le hv).ne' (pow_ne_zero n (zero_lt_one.trans_le ht).ne'),
    log_pow]
  ring

end
end Q484.Tensor



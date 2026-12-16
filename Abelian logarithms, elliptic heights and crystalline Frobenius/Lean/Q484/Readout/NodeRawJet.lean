import Q484.Arch.GridEvaluation
import Q484.Smooth.GlobalShiftLetter
import Q484.General.MarkAutomorphism

namespace Q484.Readout
open Q484.Arch Q484.Smooth Q484.General MvPolynomial
open scoped Classical

variable {K V I G : Type} [Field K] {d J : ℕ}

theorem nodeRawJet_reindex [DecidableEq I] [DecidableEq G]
    (J : ℕ) (a : I → (Fin d → ℕ) → MvPolynomial V K) (y : V → K)
    (f : G → I) (hf : Function.Injective f) :
    let e := fun x : JetIndex d J × G =>
      (f x.2, (globalJetOrder G d J x).2)
    ((polyGridJet (jetIndices d J) a).map (eval y)).submatrix e e =
      shiftedJet (jetIndices d J) (globalJetOrder G d J) 1
        (fun g k => eval y (a (f g) k)) := by
  dsimp only
  ext u v
  simp only [Matrix.submatrix_apply, Matrix.map_apply, polyGridJet, Matrix.of_apply,
    shiftedJet, globalJetOrder, Equiv.coe_fn_mk, Equiv.Perm.one_apply, hf.eq_iff]
  by_cases h : u.2 = v.2 <;> by_cases hk : v.1.val ≤ u.1.val <;> simp [h, hk]

theorem nodeRawJet [DecidableEq G] (J : ℕ)
    (a : G → (Fin d → ℕ) → MvPolynomial V K) (y : V → K) :
    ((polyGridJet (jetIndices d J) a).map (eval y)).submatrix
      (globalJetOrder G d J) (globalJetOrder G d J) =
      shiftedJet (jetIndices d J) (globalJetOrder G d J) 1
        (fun g k => eval y (a g k)) :=
  nodeRawJet_reindex J a y id Function.injective_id

variable {n N : ℕ} [NeZero N]
local notation "G₀" => Multiplicative (FullGrid (Fin n) N)

theorem nodeRawJet_mark (J : ℕ) (b : Fin n → ZMod N)
    (a : FullGrid (Fin n) N → (Fin d → ℕ) → MvPolynomial V K) (y : V → K) :
    let e := fun x : JetIndex d J × G₀ =>
      (((markMulEquiv b).symm x.2).toAdd, (globalJetOrder G₀ d J x).2)
    ((polyGridJet (jetIndices d J) a).map (eval y)).submatrix e e =
      shiftedJet (jetIndices d J) (globalJetOrder G₀ d J) 1
        (fun g k => eval y (a ((markMulEquiv b).symm g).toAdd k)) := by
  refine nodeRawJet_reindex J a y (fun g : G₀ => ((markMulEquiv b).symm g).toAdd) ?_
  intro x z hx
  apply (markMulEquiv b).symm.injective
  exact congrArg Multiplicative.ofAdd hx

end Q484.Readout

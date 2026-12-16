import Q484.Readout.NodeRawJet
import Q484.PositiveSection.ZeroSpecialize

namespace Q484.Readout
open Q484.Arch Q484.Smooth Q484.General Q484.Local Q484.PositiveSection MvPolynomial
open scoped Classical

variable {K : Type} [Field K] {n N d : ℕ} [NeZero N]
local notation "G₀" => Multiplicative (FullGrid (Fin n) N)

theorem nodeSpecializedRaw (J : ℕ) (b : Fin n → ZMod N)
    (a : FullGrid (Fin n) N → (Fin d → ℕ) → MvPolynomial (Fin n ⊕ (Fin n × Fin n)) K)
    (y : Fin n → K) :
    let e := fun x : JetIndex d J × G₀ =>
      (((markMulEquiv b).symm x.2).toAdd, (globalJetOrder G₀ d J x).2)
    ((polyGridJet (jetIndices d J) (fun x k => zeroSpecialize (a x k))).map
      (eval y)).submatrix e e =
      shiftedJet (jetIndices d J) (globalJetOrder G₀ d J) 1
        (fun g k => eval (discParameter y) (a ((markMulEquiv b).symm g).toAdd k)) := by
  simpa only [zeroSpecialize_eval] using
    nodeRawJet_mark J b (fun x k => zeroSpecialize (a x k)) y

theorem nodeSpecializedRaw_map (J : ℕ) (b : Fin n → ZMod N)
    (a : FullGrid (Fin n) N → (Fin d → ℕ) → MvPolynomial (Fin n ⊕ (Fin n × Fin n)) K)
    (y : Fin n → K) :
    let e := fun x : JetIndex d J × G₀ =>
      (((markMulEquiv b).symm x.2).toAdd, (globalJetOrder G₀ d J x).2)
    (((polyGridJet (jetIndices d J) a).map zeroSpecialize).map (eval y)).submatrix e e =
      shiftedJet (jetIndices d J) (globalJetOrder G₀ d J) 1
        (fun g k => eval (discParameter y) (a ((markMulEquiv b).symm g).toAdd k)) := by
  have he : (polyGridJet (jetIndices d J) a).map zeroSpecialize =
      polyGridJet (jetIndices d J) (fun x k => zeroSpecialize (a x k)) := by
    apply Matrix.ext
    intro u v
    simp only [Matrix.map_apply, polyGridJet, Matrix.of_apply]
    split_ifs <;> simp
  dsimp only
  rw [he]
  exact nodeSpecializedRaw J b a y

theorem nodeSpecializedRaw_plain (J : ℕ)
    (a : FullGrid (Fin n) N → (Fin d → ℕ) → MvPolynomial (Fin n ⊕ (Fin n × Fin n)) K)
    (y : Fin n → K) :
    let e := fun x : JetIndex d J × G₀ =>
      (x.2.toAdd, (globalJetOrder G₀ d J x).2)
    ((polyGridJet (jetIndices d J) (fun x k => zeroSpecialize (a x k))).map
      (eval y)).submatrix e e =
      shiftedJet (jetIndices d J) (globalJetOrder G₀ d J) 1
        (fun g k => eval (discParameter y) (a g.toAdd k)) := by
  simpa only [zeroSpecialize_eval] using
    nodeRawJet_reindex J (fun x k => zeroSpecialize (a x k)) y
      (fun g : G₀ => g.toAdd) (by
        intro x z hx
        exact congrArg Multiplicative.ofAdd hx)

theorem nodeSpecializedRaw_plain_map (J : ℕ)
    (a : FullGrid (Fin n) N → (Fin d → ℕ) → MvPolynomial (Fin n ⊕ (Fin n × Fin n)) K)
    (y : Fin n → K) :
    let e := fun x : JetIndex d J × G₀ =>
      (x.2.toAdd, (globalJetOrder G₀ d J x).2)
    (((polyGridJet (jetIndices d J) a).map zeroSpecialize).map (eval y)).submatrix e e =
      shiftedJet (jetIndices d J) (globalJetOrder G₀ d J) 1
        (fun g k => eval (discParameter y) (a g.toAdd k)) := by
  have he : (polyGridJet (jetIndices d J) a).map zeroSpecialize =
      polyGridJet (jetIndices d J) (fun x k => zeroSpecialize (a x k)) := by
    apply Matrix.ext
    intro u v
    simp only [Matrix.map_apply, polyGridJet, Matrix.of_apply]
    split_ifs <;> simp
  dsimp only
  rw [he]
  exact nodeSpecializedRaw_plain J a y

end Q484.Readout

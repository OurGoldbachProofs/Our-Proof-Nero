import Q484.Smooth.JetPower
import Q484.Smooth.JetFinite
import Q484.Smooth.TensorJet

namespace Q484.Smooth
open scoped Kronecker
noncomputable section

variable {K : Type*} [Field K] {A B R α : Type*} {d : ℕ}

def finiteJetK [DecidableEq A] (J : Type*) [DecidableEq J] (G : A → Matrix B B K) :
    Matrix ((A × B) × J) ((A × B) × J) K :=
  Matrix.of fun y x => if y.1.1 = x.1.1 then
    if y.2 = x.2 then G y.1.1 y.1.2 x.1.2 else 0 else 0

def jetSeriesK {I : Type*} [Fintype I] [DecidableEq I] (T : ℕ)
    (M : Matrix I I K) : Matrix I I K :=
  ∑ n ∈ Finset.range T, (n.factorial : K)⁻¹ • M ^ n

theorem jetSeriesK_map {I : Type*} [Fintype I] [DecidableEq I]
    (τ : K →+* ℂ) (T : ℕ) (M : Matrix I I K) :
    τ.mapMatrix (jetSeriesK T M) = jetSeries T (M.map τ) := by
  rw [jetSeriesK, jetSeries, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hp : (M ^ n).map τ = M.map τ ^ n := map_pow τ.mapMatrix M n
  change ((n.factorial : K)⁻¹ • M ^ n).map τ = _
  rw [← hp]
  ext i j
  simp [Matrix.map_apply, Matrix.smul_apply]

theorem jetPartialWord_map (τ : K →+* ℂ) (J : ℕ) (w : List (Fin d)) :
    τ.mapMatrix (w.map (jetPartial K J)).prod = (w.map (jetPartial ℂ J)).prod := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul, ih]
    have h : τ.mapMatrix (jetPartial K J k) = jetPartial ℂ J k := by
      change (jetPartial K J k).map τ = _
      ext i j
      simp [jetPartial, apply_ite τ]
    rw [h]

variable [Fintype R] [DecidableEq R]

theorem tensorJetWord_map (τ : K →+* ℂ) (J : ℕ) (w : R → List (Fin d)) :
    (tensorJetWord K J w).map τ = tensorJetWord ℂ J w := by
  ext i j
  simp only [tensorJetWord, Matrix.map_apply, Matrix.of_apply, map_prod]
  apply Finset.prod_congr rfl
  intro r _
  exact congrArg (fun L : Matrix (JetIndex d J) (JetIndex d J) ℂ =>
    L (i r) (j r)) (jetPartialWord_map τ J (w r))

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype α]

set_option maxHeartbeats 1500000 in
theorem jetDescent (τ : K →+* ℂ) (J T : ℕ) (M : α → Matrix A A K)
    (G : A → Matrix B B K) (w : α → R → List (Fin d)) :
    (finiteJetK (R → JetIndex d J) G *
      jetSeriesK T (∑ i, (M i ⊗ₖ (1 : Matrix B B K)) ⊗ₖ tensorJetWord K J (w i))).map τ =
    finiteJet (R → JetIndex d J) (fun a => (G a).map τ) *
      jetSeries T (∑ i, ((M i).map τ ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ tensorJetWord ℂ J (w i)) := by
  have hf : τ.mapMatrix (finiteJetK (R → JetIndex d J) G) =
      finiteJet (R → JetIndex d J) (fun a => (G a).map τ) := by
    change (finiteJetK (R → JetIndex d J) G).map τ = _
    ext i j
    simp [finiteJetK, finiteJet, apply_ite τ]
  have hs : τ.mapMatrix (∑ i, (M i ⊗ₖ (1 : Matrix B B K)) ⊗ₖ tensorJetWord K J (w i)) =
      ∑ i, ((M i).map τ ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ tensorJetWord ℂ J (w i) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← tensorJetWord_map τ J (w i)]
    change ((M i ⊗ₖ (1 : Matrix B B K)) ⊗ₖ tensorJetWord K J (w i)).map τ = _
    ext x y
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite τ]
  change τ.mapMatrix (finiteJetK (R → JetIndex d J) G *
    jetSeriesK T (∑ i, (M i ⊗ₖ (1 : Matrix B B K)) ⊗ₖ tensorJetWord K J (w i))) = _
  rw [map_mul, hf, jetSeriesK_map]
  exact congrArg (fun L => finiteJet (R → JetIndex d J) (fun a => (G a).map τ) *
    jetSeries T L) hs

end
end Q484.Smooth

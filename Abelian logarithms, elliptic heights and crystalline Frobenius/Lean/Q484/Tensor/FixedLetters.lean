import Q484.Tensor.ShiftMap

namespace Q484.Tensor
open MvPolynomial

/-! Lines 478–494, 536 and 541–550. Fourier and proper contractions
stay fixed. A full coupling can include the entire truncated exponential:
its entries are polynomials in the common tensor coordinates. -/
inductive StationLetter (Fourier Proper Full Shift : Type*) where
  | fourier (u : Fourier)
  | proper (u : Proper)
  | full (u : Full)
  | shift (u : Shift)

variable {Fourier Proper Full Shift I T V F K : Type*}
    [Field F] [NormedField K] [Fintype I]

noncomputable def geometricLetter
    (a : Fourier → Matrix I I F) (b : Proper → Matrix I I F)
    (P : Full → Matrix I I (MvPolynomial T F)) (h : T → F)
    (A : Shift → Matrix I I F) :
    StationLetter Fourier Proper Full Shift → Matrix I I F
  | .fourier u => a u
  | .proper u => b u
  | .full u => (P u).map (eval h)
  | .shift u => A u

noncomputable def sampledLetter
    (a : Fourier → Matrix I I F) (b : Proper → Matrix I I F)
    (P : Full → Matrix I I (MvPolynomial T F)) (H : T → MvPolynomial V F)
    (sample : Shift → Matrix I I (MvPolynomial V F))
    (correction lift : Shift → Matrix I I F) :
    StationLetter Fourier Proper Full Shift → Matrix I I (MvPolynomial V F)
  | .fourier u => (a u).map C
  | .proper u => (b u).map C
  | .full u => (P u).map (eval₂Hom C H)
  | .shift u => sample u * (correction u).map C + (lift u).map C

/-- The finite Fourier block multiplied by the exponential of the sum
of the proper contraction and tensor-weighted full contractions.
Signs may be absorbed into the supplied matrices. -/
noncomputable def couplingPolynomial [Fintype T] [DecidableEq I]
    (fourier proper : Matrix I I F) (full : T → Matrix I I F) (cut : ℕ) :
    Matrix I I (MvPolynomial T F) :=
  fourier.map C * ∑ n ∈ Finset.range cut,
    (C ((n.factorial : F)⁻¹) : MvPolynomial T F) •
      (proper.map C + ∑ t, (X t : MvPolynomial T F) • ((full t).map C : Matrix I I (MvPolynomial T F))) ^ n

theorem coupling_at_tensor (σ : F →+* K) (x : V → K)
    (h : T → F) (H : T → MvPolynomial V F)
    (hh : ∀ t, eval x (MvPolynomial.map σ (H t)) = σ (h t))
    (p : MvPolynomial T F) :
    eval x (MvPolynomial.map σ (eval₂Hom C H p)) = σ (eval h p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p t hp => simp only [map_mul, hp, eval₂Hom_X', hh, eval_X]

theorem station_letter_pairs (σ : F →+* K) (x : V → K)
    (a : Fourier → Matrix I I F) (b : Proper → Matrix I I F)
    (P : Full → Matrix I I (MvPolynomial T F)) (h : T → F)
    (H : T → MvPolynomial V F) (A : Shift → Matrix I I F)
    (sample : Shift → Matrix I I (MvPolynomial V F))
    (correction lift : Shift → Matrix I I F)
    {B δ : ℝ} (hd : 0 ≤ δ)
    (ha : ∀ u i j, ‖σ (a u i j)‖ ≤ B)
    (hb : ∀ u i j, ‖σ (b u i j)‖ ≤ B)
    (hp : ∀ u i j, ‖σ (eval h (P u i j))‖ ≤ B)
    (hh : ∀ t, eval x (MvPolynomial.map σ (H t)) = σ (h t))
    (hs : ∀ u i j, localPair B δ (σ (A u i j)) (eval x ((
      (sample u).map (MvPolynomial.map σ) * ((correction u).map σ).map C +
        ((lift u).map σ).map C : Matrix I I (MvPolynomial V K)) i j))) :
    ∀ u i j, localPair B δ (σ (geometricLetter a b P h A u i j))
      (eval x (MvPolynomial.map σ (sampledLetter a b P H sample correction lift u i j))) := by
  intro u i j
  cases u with
  | fourier t => simp [geometricLetter, sampledLetter, localPair, ha t i j, hd]
  | proper t => simp [geometricLetter, sampledLetter, localPair, hb t i j, hd]
  | full t =>
    simp only [geometricLetter, sampledLetter, Matrix.map_apply, coupling_at_tensor σ x h H hh]
    exact ⟨hp t i j, hp t i j, by simpa using hd⟩
  | shift t =>
    exact shift_map_pair σ (sample t) (A t) (correction t) (lift t) x B δ (hs t) i j

end Q484.Tensor

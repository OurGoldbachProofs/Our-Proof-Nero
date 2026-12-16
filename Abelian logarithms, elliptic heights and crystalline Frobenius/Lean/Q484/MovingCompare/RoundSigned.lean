import Q484.MovingCompare.RoundNetwork
import Q484.Upper.SignedSum
import Q484.Spectral.GaussianDigits

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Polynomial
open scoped Classical Matrix.Norms.Operator
noncomputable section
variable {s d : ℕ} {κ G : Type} [Fintype κ] [DecidableEq κ]

def roundSign (b : Bool) : ℂ →+* ℂ := if b then RingHom.id ℂ else starRingEnd ℂ

omit [DecidableEq κ] in
theorem roundSign_mul {α β : Type} (b : Bool) (U : Matrix α κ ℂ) (V : Matrix κ β ℂ) :
    (U * V).map (roundSign b) = U.map (roundSign b) * V.map (roundSign b) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem roundSign_product (b : Bool) (F : ℕ → Matrix κ κ ℂ) (n : ℕ) :
    (gaugeProduct F n).map (roundSign b) =
      gaugeProduct (fun i => (F i).map (roundSign b)) n := by
  induction n with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [gaugeProduct, Matrix.one_apply, h]
  | succ n ih => rw [gaugeProduct, roundSign_mul, ih, gaugeProduct]

theorem signed_roundChain (model : G → Entry s d → ℂ) (bad : Finset G)
    (F : ↥bad → (Fin s → Fin 2) → ℕ → Matrix κ κ ℂ)
    (A : ↥bad → Matrix (EndIndex s d) κ ℂ) (X : ↥bad → Matrix κ (EndIndex s d) ℂ)
    (h : ∀ i : ↥bad, model i.val = roundChain (F i) (A i) (X i))
    (u : ↥bad × Bool) :
    signedArrays model bad u =
      roundChain (fun w j => (F u.1 w j).map (roundSign u.2))
        ((A u.1).map (roundSign u.2)) ((X u.1).map (roundSign u.2)) := by
  funext j
  have he : signedArrays model bad u j = roundSign u.2 (model u.1.val j) := by
    cases u with
    | mk i b => cases b <;> rfl
  rw [he, h]
  unfold roundChain
  rw [← roundSign_product, ← roundSign_mul, ← roundSign_mul]
  rfl

theorem signed_roundNorm (model : G → Entry s d → ℂ) (bad : Finset G)
    (u : ↥bad × Bool) :
    arrayNorm (signedArrays model bad u) = arrayNorm (model u.1.val) := by
  cases u with
  | mk i b => cases b <;> simp [arrayNorm, arraySq, signedArrays]

theorem round_word (F : ℕ → Matrix κ κ ℂ) (s : ℕ) :
    ((List.range s).reverse.map F).prod = gaugeProduct F s := by
  induction s with
  | zero => simp [gaugeProduct]
  | succ n ih =>
    rw [List.range_succ, List.reverse_append]
    change ((F n) :: (List.range n).reverse.map F).prod = _
    rw [List.prod_cons, ih, gaugeProduct]

theorem orbitSlice_roundChain {S : Type} (U : S → Matrix κ κ ℂ)
    (word : (Fin s → Fin 2) → List S) (station : (Fin s → Fin 2) → ℕ → S)
    (h : ∀ w, word w = (List.range s).reverse.map (station w))
    (A : Matrix (EndIndex s d) κ ℂ) (X : Matrix κ (EndIndex s d) ℂ) :
    orbitSlice U word A X = roundChain (fun w j => U (station w j)) A X := by
  funext j
  change (A * ((word (j.1 0)).map U).prod * X) (j.1 2, j.2 1) (j.1 1, j.2 0) = _
  rw [h, List.map_map, round_word]
  rfl

theorem roundDigits {α : Type} (z : α → ℂ) (b k : ℕ) (hz : ∀ i, ‖z i‖ ≤ 2^k) :
    ∃ p : α → GaussianInt[X], (∀ i, (p i).natDegree ≤ b+k+1) ∧
      (∀ i, gaussianMass (p i) ≤ 2*((b+k+1 : ℕ) : ℝ)) ∧
      ∀ i, ‖z i - gaussianEval gaussianPlus b 2 (p i)‖ ≤ 1 / 2^b := by
  choose p hp using fun i => gaussianApproximation (z i) b k (hz i)
  exact ⟨p, fun i => (hp i).1, fun i => (hp i).2.1, fun i => (hp i).2.2.2⟩

theorem roundMatrixDigits {α β : Type} (Z : Matrix α β ℂ) (b k : ℕ)
    (hz : ∀ i j, ‖Z i j‖ ≤ 2^k) :
    ∃ P : Matrix α β GaussianInt[X], entryDegreeLE P (b+k+1) ∧
      (∀ i j, gaussianMass (P i j) ≤ 2*((b+k+1 : ℕ) : ℝ)) ∧
      ∀ i j, ‖Z i j - gaussianEval gaussianPlus b 2 (P i j)‖ ≤ 1 / 2^b := by
  obtain ⟨p,hp,hm,he⟩ := roundDigits (fun x : α × β => Z x.1 x.2) b k
    (fun x => hz x.1 x.2)
  exact ⟨Matrix.of fun i j => p (i,j), fun i j => hp (i,j), fun i j => hm (i,j),
    fun i j => he (i,j)⟩

end
end Q484.MovingCompare

import Q484.Upper.LetterBlocks
import Q484.Local.WaveShear

namespace Q484.Upper
open Q484.Smooth Q484.Local MvPolynomial
noncomputable section

variable {Ξ R Y D A F K V : Type} [Fintype R] [DecidableEq A]

def fusedLetter {S : Type} [CommSemiring S]
    (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : Ξ × R → Matrix D D S) (mask : Ξ → Matrix Y Y S) (l : Ξ) :
    Matrix Y Y S :=
  Matrix.of fun i j => if left l then
    if key i = key j then ∏ r, U (l,r) (row i r) (row j r) else 0
    else mask l i j

def polyAssembly [Field F] (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : Ξ × R → Matrix D D (MvPolynomial V F)) (mask : Ξ → Matrix Y Y F) :=
  fusedLetter left key row U (fun l => (mask l).map C)

theorem polyAssembly_eval [Field F] [Field K] [Algebra F K]
    (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : Ξ × R → Matrix D D (MvPolynomial V F)) (mask : Ξ → Matrix Y Y F)
    (π : Equiv.Perm D) (σ : Equiv.Perm Y)
    (hk : ∀ i j, key (σ i) = key (σ j) ↔ key i = key j)
    (hr : ∀ i r, row (σ i) r = π (row i r))
    (hm : ∀ l, left l = false → waveShear σ (mask l) = mask l)
    (x : V → K) (l : Ξ) :
    ((waveShear σ (polyAssembly left key row U mask l)).map
      (MvPolynomial.map (algebraMap F K))).map (eval x) =
    fusedLetter left key row (fun a => ((waveShear π (U a)).map
      (MvPolynomial.map (algebraMap F K))).map (eval x))
      (fun a => (mask a).map (algebraMap F K)) l := by
  ext i j
  cases hl : left l with
  | false =>
    have h := congrArg (fun T : Matrix Y Y F => T i j) (hm l hl)
    change mask l (σ i) (σ j) = mask l i j at h
    simp [waveShear, polyAssembly, fusedLetter, hl, h]
  | true =>
    by_cases h : key i = key j
    · simp [waveShear, polyAssembly, fusedLetter, hl, hk, h, hr, map_prod]
    · simp [waveShear, polyAssembly, fusedLetter, hl, hk, h]

end
end Q484.Upper

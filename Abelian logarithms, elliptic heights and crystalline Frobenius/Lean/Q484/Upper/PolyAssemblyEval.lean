import Q484.Upper.PolyWordEval
import Q484.Upper.PolyAssembly
import Q484.Upper.PolyRegister

namespace Q484.Upper
open Q484.Smooth Q484.Local MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {Ξ R Y D A F K V : Type} [Fintype R] [DecidableEq A]
    [Field F] [Field K] [Algebra F K]

theorem polyAssemblyWordEval [Fintype Y] [DecidableEq Y]
    (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : Ξ × R → Matrix D D (MvPolynomial V F)) (mask : Ξ → Matrix Y Y F)
    (π : Equiv.Perm D) (σ : Equiv.Perm Y)
    (hk : ∀ i j, key (σ i) = key (σ j) ↔ key i = key j)
    (hr : ∀ i r, row (σ i) r = π (row i r))
    (hm : ∀ l, left l = false → waveShear σ (mask l) = mask l)
    (x : V → K) (L : List Ξ) :
    ((waveShear σ (L.map (polyAssembly left key row U mask)).prod).map
      (MvPolynomial.map (algebraMap F K))).map (eval x) =
    (L.map (fusedLetter left key row (fun a => ((waveShear π (U a)).map
      (MvPolynomial.map (algebraMap F K))).map (eval x))
      (fun a => (mask a).map (algebraMap F K)))).prod := by
  rw [polyWordEval]
  simp only [polyAssembly_eval left key row U mask π σ hk hr hm x]

variable (Λ A₀ : Type) [Fintype Λ] [DecidableEq Λ] [Fintype A₀] [DecidableEq A₀]
    [DecidableEq R] {G : Type} [Fintype G] [DecidableEq G] {d J₀ : ℕ}

local notation "Ω" => (Λ × ((A₀ × (R → G)) × (R → JetIndex d J₀)))

theorem polyRegisterWordEval (left : Ξ → Bool)
    (U : Ξ × R → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V F))
    (mask : Ξ → Matrix Ω Ω F) (π : Equiv.Perm (JetIndex d J₀ × G))
    (hm : ∀ l, left l = false → waveShear (polyRegister Λ A₀ R π) (mask l) = mask l)
    (x : V → K) (L : List Ξ) :
    let key := fun i : Ω => (i.1, i.2.1.1)
    let row := fun (i : Ω) (r : R) => (i.2.2 r, i.2.1.2 r)
    ((waveShear (polyRegister Λ A₀ R π) (L.map (polyAssembly left key row U mask)).prod).map
      (MvPolynomial.map (algebraMap F K))).map (eval x) =
    (L.map (fusedLetter left key row (fun a => ((waveShear π (U a)).map
      (MvPolynomial.map (algebraMap F K))).map (eval x))
      (fun a => (mask a).map (algebraMap F K)))).prod := by
  intro key row
  exact polyAssemblyWordEval left key row U mask π (polyRegister Λ A₀ R π)
    (polyRegister_key_iff Λ A₀ R π) (polyRegister_row Λ A₀ R π) hm x L

end Q484.Upper

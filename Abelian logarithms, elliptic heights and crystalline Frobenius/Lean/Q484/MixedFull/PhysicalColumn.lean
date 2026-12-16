import Q484.MixedFull.PhysicalRegister

namespace Q484.Mixed
open Q484.Smooth MvPolynomial
open scoped Classical
variable {F H G V : Type} [DecidableEq G] {d J : ℕ}

noncomputable def physicalColumn [Zero F] (hJ : 0 < J)
    (A : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (g : G) (α : Fin d → ℕ) : F :=
  if h : jetDegree α < J then A (⟨α,h⟩,g) (⟨0,by simpa [jetDegree] using hJ⟩,g) else 0

noncomputable def physicalize [Zero F] (hJ : 0 < J)
    (A : Matrix (JetIndex d J × G) (JetIndex d J × G) F) :=
  physicalRegister J (physicalColumn hJ A)

theorem physicalize_bound [Zero F] (hJ : 0 < J)
    (A : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (P : F → Prop) (hz : P 0) (hp : ∀ i j, P (A i j)) (i j : JetIndex d J × G) :
    P (physicalize hJ A i j) := by
  refine physicalRegister_bound J (physicalColumn hJ A) P hz ?_ i j
  intro g α ha
  rw [physicalColumn, dite_eq_left ha]
  exact hp _ _

theorem physicalize_pair [Zero F] [Zero H] (hJ : 0 < J)
    (A : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (B : Matrix (JetIndex d J × G) (JetIndex d J × G) H)
    (P : F → H → Prop) (hz : P 0 0) (hp : ∀ i j, P (A i j) (B i j))
    (i j : JetIndex d J × G) : P (physicalize hJ A i j) (physicalize hJ B i j) := by
  refine physicalRegister_pair J (physicalColumn hJ A) (physicalColumn hJ B) i j P hz ?_
  intro α ha
  simp only [physicalColumn, dite_eq_left ha]
  exact hp _ _

theorem physicalize_packet [Field F] [NormedField H] (hJ : 0 < J)
    (A : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (B : Matrix (JetIndex d J × G) (JetIndex d J × G) (MvPolynomial V F))
    (σ : F →+* H) (x : V → H) (n : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hd : ∀ i j, (B i j).totalDegree ≤ n)
    (hs : ∀ i j, ‖σ (A i j)‖ ≤ C)
    (he : ∀ i j, ‖σ (A i j) - eval x (MvPolynomial.map σ (B i j))‖ ≤ ε) :
    (∀ i j, (physicalize hJ B i j).totalDegree ≤ n) ∧
    (∀ i j, ‖σ (physicalize hJ A i j)‖ ≤ C) ∧
    ∀ i j, ‖σ (physicalize hJ A i j) - eval x (MvPolynomial.map σ (physicalize hJ B i j))‖ ≤ ε :=
  ⟨physicalize_bound hJ B (fun b => b.totalDegree ≤ n) (by simp) hd,
    physicalize_bound hJ A (fun a => ‖σ a‖ ≤ C) (by simpa using hC) hs,
    physicalize_pair hJ A B (fun a b => ‖σ a - eval x (MvPolynomial.map σ b)‖ ≤ ε)
      (by simpa using hε) he⟩

end Q484.Mixed

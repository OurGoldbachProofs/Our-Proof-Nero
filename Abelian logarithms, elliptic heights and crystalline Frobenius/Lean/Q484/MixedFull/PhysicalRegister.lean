import Q484.Smooth.GlobalShiftLetter
import Q484.MovingCompare.RowSplit

namespace Q484.Mixed
open Q484.Smooth Q484.Arch Q484.MovingCompare
open scoped Classical

variable {G F H : Type} [DecidableEq G] {d : ℕ}

noncomputable def physicalRegister [Zero F] (J : ℕ) (a : G → (Fin d → ℕ) → F) :=
  shiftedJet (jetIndices d J) (globalJetOrder G d J) (Equiv.refl G) a

theorem physicalRegister_pair [Zero F] [Zero H] (J : ℕ)
    (a : G → (Fin d → ℕ) → F) (b : G → (Fin d → ℕ) → H)
    (i j : JetIndex d J × G) (P : F → H → Prop) (hz : P 0 0)
    (hp : ∀ α, jetDegree α < J → P (a i.2 α) (b i.2 α)) :
    P (physicalRegister J a i j) (physicalRegister J b i j) := by
  simp only [physicalRegister, shiftedJet, Matrix.of_apply, globalJetOrder,
    Equiv.coe_fn_mk, Equiv.refl_apply]
  by_cases h : i.2 = j.2 ∧ j.1.val ≤ i.1.val
  · simp only [h, if_true]
    rw [← h.1]
    apply hp
    unfold jetDegree
    exact lt_of_le_of_lt (Finset.sum_le_sum (fun k _ => Nat.sub_le (i.1.val k)
      (j.1.val k))) i.1.property
  · simp only [h, if_false]
    exact hz

theorem physicalRegister_bound [Zero F] (J : ℕ)
    (a : G → (Fin d → ℕ) → F) (P : F → Prop) (hz : P 0)
    (hp : ∀ g α, jetDegree α < J → P (a g α)) (i j : JetIndex d J × G) :
    P (physicalRegister J a i j) :=
  physicalRegister_pair J a a i j (fun x _ => P x) hz (hp i.2)

theorem physicalRegister_split [Field F] [Fintype G] (J : ℕ)
    (σ : F →+* ℂ) (a : G → (Fin d → ℕ) → F) (ψ : G → ℂ) (w : Fin d → ℂ)
    (bad : Finset G) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ g ∉ bad, ∀ α, jetDegree α < J →
      ‖σ (a g α) - stationJetCoeff ψ (fun _ => w) g α‖ ≤ ε) :
    ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (physicalRegister J a).map σ = globalShiftLetter J ψ w + L + E ∧
      L.rank ≤ Fintype.card (JetIndex d J) * bad.card ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  let s := (Finset.univ : Finset (JetIndex d J)) ×ˢ bad
  let Z := (physicalRegister J a).map σ - globalShiftLetter J ψ w
  refine ⟨Z - eraseRows s Z, eraseRows s Z, ?_, ?_, ?_⟩
  · unfold Z
    abel
  · have hs : s.card = Fintype.card (JetIndex d J) * bad.card := by simp [s]
    rw [← hs]
    apply rank_rows
    intro i hi j
    simp [eraseRows, hi]
  · intro i j
    by_cases hi : i ∈ s
    · simpa [eraseRows, hi] using hε
    have hg : i.2 ∉ bad := by simpa [s] using hi
    rw [eraseRows, Matrix.of_apply, ite_eq_right hi]
    exact physicalRegister_pair J a (stationJetCoeff ψ (fun _ => w)) i j
      (fun x y => ‖σ x - y‖ ≤ ε) (by simpa using hε) (h i.2 hg)

end Q484.Mixed

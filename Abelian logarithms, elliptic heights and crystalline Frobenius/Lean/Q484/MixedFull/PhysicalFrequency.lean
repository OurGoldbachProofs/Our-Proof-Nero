import Q484.MixedFull.PhysicalColumn
import Q484.CompareFull.ExpandAlphabet
import Q484.Smooth.Ideal

namespace Q484.Mixed
open Q484.CompareFull Q484.Smooth Q484.Arch MvPolynomial
open scoped Classical Matrix NumberField
variable {G K β V : Type} [Field K] [Fintype G] [DecidableEq G]
  {d J m k N : ℕ}

theorem physical_frequency [CharZero K] [Group G] [NeZero N]
    [Fintype β] [DecidableEq β] (σ : K →+* ℂ)
    (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (U : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (r : Fin k × β) (u : BoundedFrequency d m)
    (hJ : 0 < J) (A : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (bad : Finset G) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ g ∉ bad, ∀ α : Fin d → ℕ, ∀ ha : jetDegree α < J,
      ‖σ (A (⟨α,ha⟩,g) (⟨0,by simpa [jetDegree] using hJ⟩,g)) -
        stationJetCoeff
          (fun y => σ (globalShiftChar (χ r) (q r) (hq r)
            (fun i => -(u.val i : ZMod N)) y : K))
          (fun _ => U r.1 *ᵥ (fun i => -(u.val i : ℂ))) g α‖ ≤ ε) :
    ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (physicalize hJ A).map σ = frequencyIdeal σ χ q hq (fun a => U a.1) J r u + L + E ∧
      L.rank ≤ Fintype.card (JetIndex d J) * bad.card ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  unfold frequencyIdeal physicalize
  apply physicalRegister_split J σ _ _ _ bad hε
  intro g hg α ha
  rw [physicalColumn, dite_eq_left ha]
  exact h g hg α ha

theorem physical_sample_size [NumberField K] (hJ : 0 < J)
    (B : Matrix (JetIndex d J × G) (JetIndex d J × G) (MvPolynomial V K))
    (x : V → K) (den : Ideal (𝓞 K)) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i j, IdealClears den (eval x (B i j)))
    (hs : ∀ τ : K →+* ℂ, ∀ i j, ‖τ (eval x (B i j))‖ ≤ C) :
    (∀ i j, IdealClears den (((physicalize hJ B).map (eval x)) i j)) ∧
    ∀ τ : K →+* ℂ, ∀ i j, ‖τ (((physicalize hJ B).map (eval x)) i j)‖ ≤ C := by
  refine ⟨physicalize_bound hJ B (fun f => IdealClears den (eval x f)) ?_ hd, ?_⟩
  · intro a ha
    exact ⟨0, by simp⟩
  · intro τ
    exact physicalize_bound hJ B (fun f => ‖τ (eval x f)‖ ≤ C) (by simpa using hC) (hs τ)

end Q484.Mixed

import Q484.JointCrystal.CurveStage

namespace Q484.JointCrystal
open Q484.Crystal Q484.Criterion Q484.Height Q484.Stopping MvPolynomial Filter
variable {ι κ K : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
  [Field K] [CharZero K]

theorem stoppedComparison_of_curveStages
    (action : ∀ k : ℕ, Set (FrameWord ι κ k → ℤ) → Finset ℕ → Prop)
    (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (x : Col ι κ → ℂ) (hx : x .scalar ≠ 0)
    (localData : ∀ (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
      (a : MarkIndex ι κ ⊕ Fin 5 → ℕ), anchorValue p a ≠ 0 →
      ∀ r t : ℕ, let d := Fintype.card (FrameWord ι κ (2 * degreeBound p))
      ∃ (D : ℕ) (H : ℕ → ℕ → ℤ),
        (∀ᶠ n : ℕ in atTop, ∀ i < d, H n i ≤ (2:ℤ)^n) ∧
        ∀ᶠ n : ℕ in atTop, ∀ j, markStopped (degreeBound p) d x (H n) n j →
          let m := Q484.Main.stageSize d n j
          let F := curveForms (degreeBound p) d x (H n) n j
          ∃ N ≤ m^D, ∃ b : Node ι κ N, (∀ i, (b i).val = a i) ∧
          ∃ (S : Finset ℕ) (c : Node ι κ N → Cross ι κ ℂ) (c₀ z : Cross ι κ K),
            (∀ q ∈ S, Nat.Prime q) ∧ r*n+t < S.card ∧ action _ F S ∧
            Nonempty (Arithmetic (equationSpace ℂ F) (frameForm (coeff p))
              (physicalJet (2 * degreeBound p) U c (gridValue p) b) m
              (receivingJet p mp B c₀ z b =
                Q484.Readout.pureCoordinates (2 * degreeBound p) (jetDirection ι κ K)))) :
    StoppedComparison action mp B U x := by
  intro p a ha r t
  obtain ⟨D,H,hH,hdata⟩ := localData p a ha r t
  obtain ⟨j,ht,hstop⟩ := curve_stage (degreeBound p) _ rfl x hx H hH
  refine ⟨D,1,?_⟩
  intro hneg
  obtain ⟨n,⟨hs,_,hn,hf,v,hv,he⟩,hd,hnm⟩ :=
    (hstop.and (hdata.and (ht.eventually hneg))).exists
  obtain ⟨N,hN,b,hb,S,c,c₀,z,hp,hcard,hact,har⟩ := hd (j n) hs
  exact hnm ⟨N,hN,b,hb,_,S,n,v,c,c₀,z,hf,by simpa only [one_mul] using hn,
    hp,hcard,hact,hv,he,har⟩

end Q484.JointCrystal

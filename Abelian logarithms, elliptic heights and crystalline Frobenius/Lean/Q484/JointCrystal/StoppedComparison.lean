import Q484.JointCrystal.ByDegree
import Q484.JointCrystal.SectionCost
import Q484.JointCrystal.GridResetCost

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Criterion MvPolynomial Filter
noncomputable section
variable {ι κ K : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
  [Field K] [CharZero K]

/-- Simultaneous stopping and local comparison, before any choice of
finite shear tests. The bit height and prime set belong to the same
integer equations as the arithmetic comparison. -/
def StoppedComparison
    (action : ∀ k : ℕ, Set (FrameWord ι κ k → ℤ) → Finset ℕ → Prop)
    (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (x : Col ι κ → ℂ) : Prop :=
  ∀ (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (a : MarkIndex ι κ ⊕ Fin 5 → ℕ), anchorValue p a ≠ 0 →
    ∀ r t : ℕ, ∃ D C : ℕ, ∃ᶠ m : ℕ in atTop, ∃ N ≤ m^D, ∃ b : Node ι κ N,
      (∀ i, (b i).val = a i) ∧
      ∃ (F : Set (FrameWord ι κ (2 * degreeBound p) → ℤ))
        (S : Finset ℕ) (l : ℕ) (v : FrameTensor ι κ (2 * degreeBound p))
        (c : Node ι κ N → Cross ι κ ℂ) (c₀ d : Cross ι κ K),
      (∀ f ∈ F, ∀ i, (f i).natAbs ≤ 2^l) ∧ l ≤ C*m^3 ∧
      (∀ q ∈ S, Nat.Prime q) ∧ r*l+t < S.card ∧ action _ F S ∧
      v ∈ equationSpace ℂ F ∧ ‖tensorPower (2 * degreeBound p) x - v‖ ≤ ((2:ℝ)^((m/2)^5))⁻¹ ∧
      Nonempty (Arithmetic (equationSpace ℂ F) (frameForm (coeff p))
        (physicalJet (2 * degreeBound p) U c (gridValue p) b) m
        (receivingJet p mp B c₀ d b =
          Q484.Readout.pureCoordinates (2 * degreeBound p) (jetDirection ι κ K)))

set_option maxHeartbeats 800000 in
theorem physical_of_stopped
    (action : ∀ k : ℕ, Set (FrameWord ι κ k → ℤ) → Finset ℕ → Prop)
    (i j : κ → ι) (e : ℂ)
    (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (x : Col ι κ → ℂ)
    (he : U.det = V.det) (hu : U.det ≠ 0)
    (hx : ∀ t, pureColumn t → x t = unmarkedColumns V U t)
    (images : ∀ k : ℕ, ∃ r t : ℕ, ∀ (F : Set (FrameWord ι κ k → ℤ)) (S : Finset ℕ) (l : ℕ),
      (∀ f ∈ F, ∀ a, (f a).natAbs ≤ 2^l) → (∀ q ∈ S, Nat.Prime q) →
      r*l+t < S.card → action k F S → marksStable i j e (equationSpace ℂ F) ∧
      (∀ q ∈ S, ∀ [Fact q.Prime], ∀ a, pureLift F q a))
    (cmp : StoppedComparison action mp B U x) : PhysicalByDegree mp B U := by
  intro p s a ha
  have hv : V.det ≠ 0 := by rwa [← he]
  have hsc : x .scalar ≠ 0 := by rw [hx .scalar trivial]; exact hu
  obtain ⟨r,t,horb⟩ := stoppedOrbit ι κ (2 * degreeBound p) s
  obtain ⟨r',t',him⟩ := images (2 * degreeBound p)
  obtain ⟨D,C,hcmp⟩ := cmp p a ha (r+r') (t+t')
  refine ⟨D, ?_⟩
  apply ((hcmp.and_eventually (eventually_ge_atTop 4096)).and_eventually
    ((sectionCost_cubic (Fintype.card (FrameWord ι κ (2 * degreeBound p))) C).and
      (gridResetCost (2 * degreeBound p) D i j e U V x hu hsc))).mono
  rintro m ⟨⟨⟨N,hN,b,hb,F,S,l,v,c,c₀,d,hf,hl,hp,hcard,hact,hw,hd,tar⟩,hm⟩,hsec,hgrid⟩
  rw [add_mul] at hcard
  obtain ⟨hs,hlift⟩ := him F S l hf hp (by omega) hact
  obtain ⟨hL,hG,hT⟩ := hgrid N hN
  exact ⟨N,hN,b,hb,equationSpace ℂ F,c,c₀,d,
    horb i j e U V x v F S l m he hv hx hw hf hp (fun q hq _ z _ => hlift q hq z)
      (by omega) hs hm (hsec l hl) hL hG hT hd,tar⟩

end
end Q484.JointCrystal


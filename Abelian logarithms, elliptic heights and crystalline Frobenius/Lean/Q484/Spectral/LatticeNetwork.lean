import Q484.Spectral.LatticeSignedSum
import Q484.Spectral.SweepNet

namespace Q484.Spectral
open Real Finset
open scoped Classical
noncomputable section
attribute [local instance] LatticePorts.positive

variable {r R N : ℕ} {g : Fin r → ℝ} {J : Type} [Fintype J]
    (D : J → LatticePorts r R g)

structure PortShuffle where
  outCell : ∀ a, Fin (R ^ 3) → ↥(reachedChecks R (D a).sites) → Equiv.Perm (ZMod (D a).m)
  outCheck : ∀ a, Fin (R ^ 3) → ↥(reachedChecks R (D a).sites) → Equiv.Perm (ZMod (D a).m)
  inCell : ∀ a, Fin (R ^ 3) → ↥(reachedChecks R (D a).sites) →
    ↥((D a).sites.erase (D a).star) → Equiv.Perm (ZMod (D a).m)
  inCheck : ∀ a, Fin (R ^ 3) → ↥(reachedChecks R (D a).sites) →
    ↥((D a).sites.erase (D a).star) → Equiv.Perm (ZMod (D a).m)

def shuffledPorts (p : PortShuffle D) (a : J) : LatticePorts r R g :=
  { D a with outCell := p.outCell a, outCheck := p.outCheck a, inCell := p.inCell a, inCheck := p.inCheck a }

variable {Ω L : Type} [Fintype Ω] [Nonempty Ω] [Fintype L]
    (draw : Ω → PortShuffle D)
    (sgnBits : Ω → latticeInputs D → latticeWords D → latticeLegs D → L → Bool)
    (E Z G : Ω → latticeFillings D → Fin (R*N) → ℝ)

def latticeMatrix (e : Finset (Fin (R*N))) (w : Ω) :
    Matrix (latticeOutputs D) (latticeInputs D) ℂ :=
  fun x y => (maskedEntry univ (latticeSignedCoeff (shuffledPorts D (draw w)) (sgnBits w) x y)
    (E w) (Z w) (G w) e : ℂ)

set_option maxHeartbeats 800000 in
theorem latticeNetwork (b q : ℕ) (e : Fin (R*N) ≃ (Fin r → Fin R) × Fin (R^3))
    (ε l u C A : ℝ) (he : 0 ≤ ε) (hq : 0 < q)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (ha : (Fintype.card (latticeInputs D) : ℝ) ≤ 2 ^ A) (hc : A ≤ C * N)
    (chain : ∀ s, SweepChain (latticeInputs D) ε (latticeMatrix D draw sgnBits E Z G s)
      s.card (R*N-s.card))
    (hE : ∀ w i j, ∃ a : ℤ, E w i j = (a : ℝ) / 2 ^ b)
    (hZ : ∀ w i j, ∃ a : ℤ, Z w i j = (a : ℝ) / 2 ^ b)
    (hG : ∀ w i j, ∃ a : ℤ, G w i j = 2 ^ q * (a : ℝ))
    (split : ∀ w (i : latticeFillings D) j, latticeCellY D i.2.1 i.2.2 ((e j).2,(e j).1) =
      ((E w i j + (Z w i j + G w i j) : ℝ) : ℂ)) :
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C R
    ∃ w, ∀ (x : latticeOutputs D) (y : latticeInputs D), ∃ p z : ℤ,
      latticeRawContraction (shuffledPorts D (draw w)) (sgnBits w) y x =
        (((∑ t ∈ (sweepWords (C := Fin r → Fin R) (I := Fin (R^3)) l u).image sweepMultiplicity,
          sweepPatternEntry e univ (latticeSignedCoeff (shuffledPorts D (draw w)) (sgnBits w) x y)
            (E w) (Z w) (G w) t) +
          2 ^ ⌈rate * N⌉₊ * (p : ℝ) + (z : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
        |(z : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-rate * N) := by
  intro rate
  obtain ⟨w,hw⟩ := sweepNetworkErrors R N b q e ε l u C A he hq hu hl ha hc
    (latticeMatrix D draw sgnBits E Z G) chain (univ : Finset (latticeFillings D))
    (fun w => latticeSignedCoeff (shuffledPorts D (draw w)) (sgnBits w))
    (fun w _ _ => E w) (fun w _ _ => Z w) (fun w _ _ => G w)
    (fun w _ _ i _ => hE w i) (fun w _ _ i _ => hZ w i)
    (fun w _ _ i _ => hG w i) (fun _ _ _ _ => rfl)
  refine ⟨w, fun x y => ?_⟩
  obtain ⟨p,z,hp,hz⟩ := hw x y
  refine ⟨p,z,?_,hz⟩
  exact (latticeRawContraction_signed (shuffledPorts D (draw w)) (sgnBits w) y x
    (e.trans (Equiv.prodComm _ _)) (E w) (Z w) (G w) (split w)).trans
    (congrArg Complex.ofReal hp)

end
end Q484.Spectral



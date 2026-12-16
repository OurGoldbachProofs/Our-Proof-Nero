import Q484.Spectral.LatticeKeptValue
import Q484.Spectral.LatticeIdentity
import Q484.Spectral.LatticeRealizes
import Q484.Spectral.LatticeRealizedNetwork
import Q484.Spectral.LatticeErrorDigits

namespace Q484.Spectral
open Real Finset
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R n N : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)
  (e : Fin (R*N) ≃ (Fin r → Fin R) × Fin (R^3))
  (E Z G : CellArray c ℝ)
  (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))

include split ord in
set_option maxHeartbeats 1400000 in
theorem latticeTwoErrors (b q : ℕ) (ε l u C A : ℝ)
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (ha : (Fintype.card (latticeInputs (chamberPorts P c)) : ℝ) ≤ 2 ^ A) (hc : A ≤ C * N)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ)) :
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C R
    ∃ w : latticeDraw c seq, ∀ x y, ∃ p z : ℤ,
      latticeRawContraction (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
        (latticeSignBits c seq w) y x =
        ((latticeKeptValue c seq e E Z G l u w x y +
          2 ^ ⌈rate * N⌉₊ * (p : ℝ) + (z : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
        |(z : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-rate * N) := by
  have he0 : 0 ≤ ε := by rw [← he]; positivity
  have hE := latticeErrorDigits c b q E Z G split hZ hG
  have chain := latticeRealizes c seq ord e (fun x y => (E x y : ℂ)) ε he
  have hid := funext fun s => funext fun w => latticeIdentity c seq ord e E Z G split s w
  rw [hid] at chain
  exact latticeRealizedNetwork (chamberPorts P c) (latticeDrawShuffle c seq)
    (latticeSignBits c seq) (fun _ => latticeSample (K := ℝ) c e E) (fun _ => latticeSample (K := ℝ) c e Z)
    (fun _ => latticeSample (K := ℝ) c e G) b q e ε l u C A he0 hq hu hl ha hc chain
    (fun _ i j => by unfold latticeSample; exact hE _ _)
    (fun _ i j => by unfold latticeSample; exact hZ _ _)
    (fun _ i j => by unfold latticeSample; exact hG _ _)
    (fun _ => latticeSample_split c e E Z G split)

end
end Q484.Spectral




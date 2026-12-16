import Q484.Tensor.ProbeGridAllowance
import Q484.Tensor.ProbeLiftFamily

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

def genericAlphabet {r R : ℕ} {T : Type} [Fintype T] (U : T → FixedPorts r R) :
    ∀ s, Fintype (latticeSiteAlphabet U s) := fun _ => inferInstance

def genericProfile {r R : ℕ} {T : Type} [Fintype T] {U : T → FixedPorts r R}
    {g : Fin r → ℝ} (d : PortChoice U g) (E Z G : CellArray d ℝ)
    (l u : ℝ) (Q : (Fin r → Fin R) → OrdinarySystem (Fin r))
    (a : (Fin r → Fin R) → ℝ) (M W A L : ℝ) (p : GridProfile r R l u) : Prop :=
  ∑ o, sweepCellValue p Q (latticeSiteAlphabet U)
      (latticeCellFamily d E Z G) a o / R ≤ gridAllowance r R (M+3*W) (A-M) L l u 0 0 p

variable {r R : ℕ} {J B : Type} [Fintype J] [Fintype B]
  {P : J → FixedPorts r R} {U : B → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (d : PortChoice U g)
  (E Z G : CellArray c ℝ)

theorem probeSpecificCells {l u : ℝ} (p : GridProfile r R l u)
    (I : Set (Fin r)) [Fintype ↥I] (hs : ∀ j, ∀ s ∈ (P j).sites, s ∈ I)
    (Q : (Fin r → Fin R) → OrdinarySystem (Fin r))
    (Q₀ : (Fin r → Fin R) → OrdinarySystem ↥I)
    (a t loss H : (Fin r → Fin R) → ℝ) (M A L W : ℝ)
    (hR : 0 < R) (hM : 0 ≤ M) (ha : M ≤ A) (hL : 0 ≤ L)
    (hd : ∀ o, 0 ≤ loss o) (hδ : ∀ o, loss o = W - H o)
    (hH : ∀ o, 0 ≤ H o) (ht : ∀ o, t o ∈ Set.Icc (0:ℝ) (L + loss o))
    (support : ∀ o (Y : ↥I → Type) [∀ i, Fintype (Y i)] (X : (∀ i, Y i) → ℂ),
      a o * (log ((Q o).placed (fun i : ↥I => i.val) Y X) / log 2) =
        t o * (log ((Q₀ o).value Y X) / log 2))
    (hE : E ≠ 0 → ∀ o, latticeCellCost c (Q o) (a o) E ≤ A + loss o)
    (hZ : Z ≠ 0 → ∀ o, latticeCellCost c (Q o) (a o) Z ≤ M + loss o)
    (hG : G ≠ 0 → ∀ o, latticeCellCost c (Q o) (a o) G ≤ A + loss o)
    (hcost : ∀ o, a o * (log ((Q o).value (latticeSiteAlphabet U) (probeTensor d)) / log 2) ≤ 3*H o) :
    genericProfile (probeJoin c d) (probeLift c d E) (probeLift c d Z)
      (probeLift c d G) l u Q a M W A L p := by
  unfold genericProfile
  let huniq (s : Fin r) (h : s ∉ I) : Unique (latticeSiteAlphabet P s) :=
    ⟨⟨fun j => (h (hs j.val s j.property)).elim⟩, fun _ =>
      funext fun j => (h (hs j.val s j.property)).elim⟩
  refine @probeGridAllowance r R l u p I _ Q Q₀ (latticeSiteAlphabet P) (latticeSiteAlphabet U)
    (latticeSiteAlphabet (Sum.elim P U)) (fun _ => inferInstance) (fun _ => inferInstance) (genericAlphabet (Sum.elim P U)) huniq (probeAlphabet P U)
    (latticeCellFamily c E Z G) (probeTensor d) (probeTensor_ne d) _
    (probeLiftFamily c d E Z G) a t loss H M A L W hR hM ha hL hd hδ hH ht support ?_ hcost
  intro o i j hn
  exact latticeCellSingle c E Z G (fun _ => Q o) (fun _ => a o) (M + loss o) (A + loss o)
    (fun he _ => hE he o) (fun hz _ => hZ hz o) (fun hg _ => hG hg o) o i j hn

end
end Q484.Tensor



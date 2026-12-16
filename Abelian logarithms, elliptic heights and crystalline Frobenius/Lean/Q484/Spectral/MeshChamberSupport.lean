import Q484.Spectral.DirectionChamber
import Q484.Spectral.MeshBoundarySample

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r : ℕ} {J D : Type} {P : ∀ R, J → FixedPorts r R}
    {x : Fin r → ℝ × ℝ} {g : D → (ℝ × ℝ) →ₗ[ℝ] ℝ} {i : J → D → Fin r}

structure MeshChamberData (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ)
    (g : D → (ℝ × ℝ) →ₗ[ℝ] ℝ) (i : J → D → Fin r) : Prop where
  sites : ∀ R a, (P R a).sites = (P 0 a).sites
  injective : Function.Injective x
  member : ∀ a d, i a d ∈ (P 0 a).sites
  largest : ∀ a d j, j ∈ (P 0 a).sites → g d (x j) ≤ g d (x (i a d))

namespace MeshChamberData
def choice (H : MeshChamberData P x g i) (R : ℕ) (d : D)
    (hd : ∀ v ∈ directionWalls x, g d v ≠ 0) :
    PortChoice (P R) (fun j => g d (x j)) where
  star a := i a d
  mem a := by rw [H.sites]; exact H.member a d
  largest a j hj hn := by
    rw [H.sites] at hj
    exact lt_of_le_of_ne (H.largest a d j hj)
      (fun he => hn (directionProjection_injective x (g d) hd he))

variable (H : MeshChamberData P x g i)

include H in
theorem sameStar (d e : D) (hd : ∀ v ∈ directionWalls x, g d v ≠ 0)
    (he : ∀ v ∈ directionWalls x, g e v ≠ 0)
    (hs : ∀ v ∈ directionWalls x, g d v < 0 ↔ g e v < 0) :
    (fun a => i a d) = fun a => i a e :=
  directionPortChoice_star x (g d) (g e) (P 0) (H.choice 0 d hd) (H.choice 0 e he) hs

variable [Fintype J] {S : Type} [Fintype S] {R : ℕ}
    {snap : ↥(latticeLocations (P R)) → S}

theorem support (Y : (∀ s, incidenceBasis snap (latticeBoundaryAlphabet (P R)) s) → ℂ)
    (hy : ∀ {f : Fin r → ℝ} (c : PortChoice (P R) f),
      Function.Bijective (fun z : {z // Y z ≠ 0} => (latticeMeshEquiv c snap z.val).2))
    (d : D) (hd : ∀ v ∈ directionWalls x, g d v ≠ 0) :
    Function.Bijective (fun z : {z // Y z ≠ 0} =>
      (latticeMeshEquiv (H.choice R d hd) snap z.val).2) :=
  hy (H.choice R d hd)

theorem sample {admissible : OrdinarySystem S → ℝ → Prop}
    {N h : ℕ} {rate cost : ℝ}
    (hs : MeshBoundarySample (P R) snap admissible N h rate cost) :
    ∃ Y : (∀ s, incidenceBasis snap (latticeBoundaryAlphabet (P R)) s) → ℂ,
      Y ≠ 0 ∧ (∀ z, Y z = 0 ∨ Y z = 1 ∨ Y z = -1) ∧
      ∀ d (hd : ∀ v ∈ directionWalls x, g d v ≠ 0),
        Function.Bijective (fun z : {z // Y z ≠ 0} =>
          (latticeMeshEquiv (H.choice R d hd) snap z.val).2) := by
  obtain ⟨Y, _, hn, hv, hb, _⟩ := hs
  exact ⟨Y, hn, hv, fun d hd => hb (H.choice R d hd)⟩

end MeshChamberData
end
end Q484.Spectral

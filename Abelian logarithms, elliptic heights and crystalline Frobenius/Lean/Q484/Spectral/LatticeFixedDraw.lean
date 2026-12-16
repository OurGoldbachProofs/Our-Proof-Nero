import Q484.Spectral.LatticeCheckDraw

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R n : ℕ} {A : Type} {P : A → FixedPorts r R}
    {g h : Fin r → ℝ} (c : PortChoice P g)

private def extendEndpoints (a : A)
    (out : Fin (R^3) → ↥(reachedChecks R (P a).sites) → Equiv.Perm (ZMod (P a).m))
    (inp : Fin (R^3) → ↥(reachedChecks R (P a).sites) →
      ↥((P a).sites.erase (c.star a)) → Equiv.Perm (ZMod (P a).m))
    (k : Fin (R^3)) (y : Fin r → ℕ) (j : Fin r) : Equiv.Perm (ZMod (P a).m) :=
  if hy : y ∈ reachedChecks R (P a).sites then
    if hj : j ∈ (P a).sites.erase (c.star a) then inp k ⟨y,hy⟩ ⟨j,hj⟩
    else out k ⟨y,hy⟩
  else Equiv.refl _

variable (p : PortShuffle (chamberPorts P c))

def fixedShuffle (a : A) : FixedPorts r R :=
  { P a with
    cell := extendEndpoints c a (p.outCell a) (p.inCell a)
    check := extendEndpoints c a (p.outCheck a) (p.inCheck a) }

def fixedShuffleChoice (d : PortChoice P h) : PortChoice (fixedShuffle c p) h where
  star := d.star
  mem := d.mem
  largest := d.largest

theorem shuffledPorts_eq_fixedShuffle :
    shuffledPorts (chamberPorts P c) p =
      chamberPorts (fixedShuffle c p) (fixedShuffleChoice c p c) := by
  funext a
  dsimp only [shuffledPorts, chamberPorts, fixedShuffleChoice, fixedShuffle]
  congr 1
  · funext k y
    simp [extendEndpoints, y.property]
  · funext k y
    simp [extendEndpoints, y.property]
  · funext k y j
    unfold extendEndpoints
    rw [dif_pos y.property, dif_pos j.property]
  · funext k y j
    unfold extendEndpoints
    rw [dif_pos y.property, dif_pos j.property]

variable (seq : Fin n ≃ SweepNode P)
    (w : ∀ i : Fin n, nodeDraw (latticeStop c seq) (fun e => ZMod (P e.1).m) i)

abbrev latticeFixedDraw := fixedShuffle c (latticeDrawShuffle c seq w)

abbrev latticeDrawChoice (d : PortChoice P h) : PortChoice (latticeFixedDraw c seq w) h :=
  fixedShuffleChoice c (latticeDrawShuffle c seq w) d

theorem latticeFixedDraw_eq :
    shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w) =
      chamberPorts (latticeFixedDraw c seq w) (latticeDrawChoice c seq w c) :=
  shuffledPorts_eq_fixedShuffle c (latticeDrawShuffle c seq w)

end
end Q484.Spectral

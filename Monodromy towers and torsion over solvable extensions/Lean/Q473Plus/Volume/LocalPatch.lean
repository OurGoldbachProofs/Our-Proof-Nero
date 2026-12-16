import Q473Plus.Volume.Subdivision

namespace Q473Plus.Volume.Cartier.RefinedCone
open scoped Classical

variable {r k d : ℕ} {L : AddSubgroup (Fin r → ℤ)} [Finite ((Fin r → ℤ) ⧸ L)]
    {v : Fin r → ℕ} (U : RefinedCone L v k d)
    {G : Type} [Group G] (T : G) {m n p : ℕ} {ε : ℚ}
    (hn : (n : ℚ) = m * ε)
    (hp : (p : ℚ) = m * (if ε * (primitiveRay L v T).length < 1 ∧
      (primitiveRay L v T).finiteRay then 1 / (primitiveRay L v T).order else 0))
    {S : Type} [CommRing S] (z : Fin d → S) (u : Fin r → Sˣ) (b : Sˣ) (residual : S)

noncomputable def localPatch : ToricPatch (primitiveRay L v T) m ε S where
  r := r
  d := d
  a := U.a
  z := z
  w := U.matrix
  u := fun i => ↑(u i)
  v := v
  e := windingIndex L v
  column := U.column
  hlen := rfl
  he := rfl
  n := n
  p := p
  hn := hn
  hp := hp
  other := (b : S) * ∏ j ∈ Finset.univ.erase U.a, z j ^ U.w U.b j
  residual := residual

theorem local_extracted_eq :
    (b : S) * (∏ j, z j ^ U.w U.b j) =
      (U.localPatch T hn hp z u b residual).extracted := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ U.a), ← mul_assoc, U.diagonal]
  rfl

theorem local_multiplier_eq :
    (∏ i, toricCoordinates U.matrix z (fun k => ↑(u k)) i) ^ n *
        ((b : S) * (∏ j, z j ^ U.w U.b j)) ^ p * residual =
      (U.localPatch T hn hp z u b residual).multiplier := by
  rw [U.local_extracted_eq T hn hp z u b residual]
  rfl

end Q473Plus.Volume.Cartier.RefinedCone

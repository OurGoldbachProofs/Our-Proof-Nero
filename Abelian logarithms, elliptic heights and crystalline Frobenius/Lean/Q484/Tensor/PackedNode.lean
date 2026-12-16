import Q484.Tensor.PackedSystems

namespace Q484.Tensor
open Q484.Spectral Real Q484.Upper Q484.Criterion
open scoped Classical

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

theorem packed_node {s d t U A : ℕ} {I H Γ J : Type}
    [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    [Fintype J] [Nonempty Γ] (L : ℕ) (F : StationFamily s U Γ) (ρ : J → ℕ)
    (lower : ∀ p q r v, cartesianLength q r ≤ F.Δ {p,q,r,v})
    (tree : ∀ p q r v, F.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : F.localExtension) (wires : F.wireValues)
    (ha : 0 < A) (hi : 0 < Fintype.card I) (hh : 0 < Fintype.card H)
    (hd : 0 < d) (hu : 2 ≤ U) (hs : s + 1 ≤ U)
    (hc : A * Fintype.card I ≤ 2^U)
    (vol : (A:ℝ)*Fintype.card I*Fintype.card H ≤ 2^s*d*(1+1/(U:ℝ)^200))
    (gain : 7 * log 2 + 600 * log U ≤
      (s:ℝ)*log 2 - log A - 2*log (Fintype.card H))
    (hdU : log d / log 2 ≤ (U:ℝ)) (ht : (t:ℝ) ≤ 2*(U:ℝ)^100)
    (diag : F.diagonals d t) (atg : F.comparison d t)
    (rank : ∀ j, (ρ j:ℝ) ≤ (A:ℝ)*Fintype.card I*Fintype.card H*((U:ℝ)^500)⁻¹) :
    ∃ c h : ℝ, 0 ≤ c ∧ 0 ≤ h ∧ c + h ≤ (s:ℝ) + log d / log 2 + ((U:ℝ)^100)⁻¹ ∧
    1 ≤ (s:ℝ) - 2*h ∧
    ∃ plane : NodePlane (Option (J × Bool)) s d t L U c h,
    ∃ G : plane.Ω → OrdinarySystem (ChainSites s),
      plane.φ = systemValue G d t ∧
      Nonempty (∀ j, ∀ ω, PhysicalSystem s d t A (ρ j) I H
        (G ω) plane.a (edgeExpense s (stationAbscissa s U) U c h)) := by
  let c := logb 2 ((packingRepeat A U : ℝ) * Fintype.card I)
  let h := logb 2 ((packingBound A (packingRepeat A U) s : ℝ) * Fintype.card H)
  obtain ⟨hc₀,hh₀,hdim,hgap,sys⟩ :=
    packed_systems (t := t) (I := I) (H := H) F ρ lower tree extn wires
      ha hi hh hd hu hs hc vol gain rank
  exact ⟨c,h,hc₀,hh₀,hdim,hgap,
    F.node (Option (J × Bool)) L c h hd hdU ht diag atg,
    imageSystem F.chain d t,rfl,⟨fun j ω => Classical.choice (sys j ω)⟩⟩

end Q484.Tensor

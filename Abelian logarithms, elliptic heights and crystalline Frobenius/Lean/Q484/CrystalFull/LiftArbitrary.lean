import Q484.CrystalFull.LiftAll
import Q484.CrystalFull.LiftSomePlace
import Q484.CrystalFull.LocalEmbedding
import Q484.CrystalFull.ResidueLift

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
set_option backward.isDefEq.respectTransparency false

/- Each single lift may occur at a different prime above p. Neither
the prime nor the embedding of the residue field is prescribed. -/
set_option maxHeartbeats 4200000 in
theorem common_graph_of_arbitrary_places
    {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (B : ValuationSubring K)
    [DecidableEq (ResidueField B)] (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p]
    [Algebra (ZMod p) (ResidueField B)]
    {I k : Type*} [Finite I] [Field k] [Algebra (ZMod p) k]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (v : k →+* ResidueField B)
    (V : I → WeierstrassCurve k) (T : I → Bool × Bool → MvPolynomial Bool k)
    (Y : I → WeierstrassCurve (ResidueField B)) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (hY : ∀ i, (V i).map v = Y i)
    (hβ : ∀ i, represents (Y i) (MvPolynomial.map v ∘ T i) (β i))
    (single : ∀ i, AtSomePlace (K := K) p (V i) (T i)) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, DefinedMarkedGraph B F (Y i) (β i) := by
  let m (i : I) := Classical.choice ((single i).at_fixed_place B)
  letI : ∀ i, (m i).model.IsElliptic := fun i => (m i).good
  letI : ∀ i, (m i).generic.IsElliptic := fun i => (m i).goodGeneric
  letI : ∀ i, (m i).special.IsElliptic := fun i => (m i).goodSpecial
  letI : ∀ i, (m i).target.IsElliptic := fun i => (m i).goodTarget
  choose ρ matchEmb using fun i => residue_embedding_adjust B p (m i).embedding v
  choose τ g hk hK using fun i => lift_residue_automorphism B p (ρ i)
  let σ (i : I) := (τ i).toRingEquiv
  letI : ∀ i, ((m i).generic.map (σ i).toRingHom).IsElliptic := fun i =>
    ⟨by rw [WeierstrassCurve.map_Δ]; exact (m i).generic.isUnit_Δ.map _⟩
  letI : ∀ i, ((m i).special.map (ρ i).toRingHom).IsElliptic := fun i =>
    ⟨by rw [WeierstrassCurve.map_Δ]; exact (m i).special.isUnit_Δ.map _⟩
  obtain ⟨F,hF,hL,h⟩ := common_field_corrected_point_lifts B L
    (fun i => (m i).target) (fun i => (m i).action) (fun i => (m i).model)
    (fun i => (m i).generic) (fun i => (m i).special) (fun i => (m i).he)
    (fun i => (m i).hd) (fun i => (m i).marking) (fun i => (m i).lift)
    (fun i => (m i).generic_graph) (fun i => (m i).reduction)
    (fun i => (m i).residueRule) (fun i => (m i).commutes)
    (fun i => (m i).embedding) v V T Y β (fun i => (m i).equation) hY
    (fun i => (m i).graph) hβ (fun i => (m i).linear)
    (fun i => (g i).toRingHom) σ ρ hK hk
    matchEmb
  refine ⟨F,hF,hL,fun i => ?_⟩
  obtain ⟨W,U,a,b,rest⟩ := h i
  exact ⟨W,U,(m i).generic.map (σ i).toRingHom,(m i).special.map (ρ i).toRingHom,
    inferInstance,inferInstance,a,b,rest⟩

end Q484.CrystalFull


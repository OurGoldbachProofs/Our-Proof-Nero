import Q484.CrystalFull.ResidueMarked

namespace Q484.CrystalFull
open Q484.Crystal

/-- All the markings on a curve use the same equivalence of point groups.
The source of the coefficient embeddings may be any field. -/
theorem residue_marked_family_semilinear {F k I : Type*} [Field F] [Field k] [DecidableEq k]
    (V : WeierstrassCurve F) (T : I → Bool × Bool → MvPolynomial Bool F)
    (u v : F →+* k) (ρ : k ≃+* k) (hρ : ρ.toRingHom.comp u = v)
    (C D : WeierstrassCurve k) [C.toAffine.IsElliptic] [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (hC : V.map u = C) (hD : V.map v = D)
    (a : I → AddMonoid.End C.toAffine.Point) (b : I → AddMonoid.End D.toAffine.Point)
    (ha : ∀ i, represents C (MvPolynomial.map u ∘ T i) (a i))
    (hb : ∀ i, represents D (MvPolynomial.map v ∘ T i) (b i)) :
    ∃ e : C.toAffine.Point ≃+ D.toAffine.Point,
      (∀ x, affineCoords D.toAffine (e x) = ρ.toRingHom ∘ affineCoords C.toAffine x) ∧
      ∀ i x, e (a i x) = b i (e x) := by
  have eq : C.map ρ.toRingHom = D := by
    rw [← hC, WeierstrassCurve.map_map, hρ, hD]
  clear hD
  subst D
  refine ⟨point_conjugacy ρ C,point_conjugacy_coords ρ C,fun i x => ?_⟩
  obtain ⟨c,hc,hcomm⟩ := represents_conjugate_strong ρ C _ (a i) (ha i)
  have ht : (fun j => MvPolynomial.map ρ.toRingHom ((MvPolynomial.map u ∘ T i) j)) =
      MvPolynomial.map v ∘ T i := by
    funext j
    simp only [Function.comp_apply,MvPolynomial.map_map,hρ]
  rw [ht] at hc
  have he := same_endomorphism _ _ c (b i) hc (hb i)
  rw [← he,hcomm]

theorem residue_marked_semilinear {F k : Type*} [Field F] [Field k] [DecidableEq k]
    (V : WeierstrassCurve F) (T : Bool × Bool → MvPolynomial Bool F)
    (u v : F →+* k) (ρ : k ≃+* k) (hρ : ρ.toRingHom.comp u = v)
    (C D : WeierstrassCurve k) [C.toAffine.IsElliptic] [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (hC : V.map u = C) (hD : V.map v = D)
    (a : AddMonoid.End C.toAffine.Point) (b : AddMonoid.End D.toAffine.Point)
    (ha : represents C (MvPolynomial.map u ∘ T) a)
    (hb : represents D (MvPolynomial.map v ∘ T) b) :
    ∃ e : C.toAffine.Point ≃+ D.toAffine.Point,
      (∀ x, affineCoords D.toAffine (e x) = ρ.toRingHom ∘ affineCoords C.toAffine x) ∧
      ∀ x, e (a x) = b (e x) := by
  obtain ⟨e,hcoord,he⟩ := residue_marked_family_semilinear V (fun _ : Unit => T) u v ρ hρ C D hC hD
    (fun _ => a) (fun _ => b) (fun _ => ha) (fun _ => hb)
  exact ⟨e,hcoord,he ()⟩

end Q484.CrystalFull


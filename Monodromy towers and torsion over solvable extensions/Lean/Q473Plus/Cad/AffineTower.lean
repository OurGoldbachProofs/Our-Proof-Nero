import Q473Plus.Cad.AffineDominance
import Q473Plus.Cad.FiberCoordinates

open UniformBombieriLang.BirationalTypes
open UniformBombieriLang.UniformPoints.PointBounds
open MvPolynomial Set

namespace Q473Plus.Cad

theorem affine_tower {k L : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] {n m : ℕ}
    {R S X G : Type*} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [Group G]
    (lang : Uniform) (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k) [IsGalois K k]
    (d : ℕ) (hk : Module.rank (IntermediateField.adjoin ℚ t) K ≤ d)
    (ξ : Fin n → L) (w : Fin m → L) (hw : ∀ i, ∃ a b : MvPolynomial (Fin n) k,
      aeval ξ b ≠ 0 ∧ w i = aeval ξ a / aeval ξ b)
    (W : IntermediateField k L) (gen : W = IntermediateField.adjoin k (Set.range w))
    (hne : W ≠ ⊥) (hg : GeneralType k W)
    (q : MvPolynomial (Fin n) k →+* S) (surj : Function.Surjective q)
    (ker : RingHom.ker q = RingHom.ker (aeval (R := k) ξ))
    (base : X → R →+* k) (Z : ℕ → Set X)
    (hz : ∀ r : R, r ≠ 0 → ∃ j, ∀ x, base x r = 0 → x ∈ Z j)
    (σ : X → (k ≃ₐ[K] k) →* G) (T : Subgroup G)
    (B : X → Type*) [∀ x, CommRing (B x)] [∀ x, Algebra K (B x)]
    [∀ x, MulAction G (B x →ₐ[K] k)] (y : ∀ x, B x →ₐ[K] k)
    (stab : ∀ x, ∀ g : G, g ∈ T ↔ g • y x = y x)
    (act : ∀ x, ∀ ω : k ≃ₐ[K] k, ∀ b, ω (y x b) = (σ x ω • y x) b)
    (v : X → S →+* k) (pull : ∀ x r, v x (algebraMap R S r) = base x r)
    (c : ∀ x, Fin n → B x) (coords : ∀ x i, v x (q (MvPolynomial.X i)) = y x (c x i))
    (const : ∀ x a, v x (q (C a)) = a) :
    ∃ j, ∀ x, (σ x).range ≤ T → x ∈ Z j := by
  classical
  rcases isEmpty_or_nonempty X with h | hx
  · exact ⟨0, fun x => (h.false x).elim⟩
  let ev := fun z : Fin n → k =>
    if hz' : z ∈ zeroLocus k (RingHom.ker q) then
      q.liftOfSurjective surj ⟨eval z, fun P hP => hz' P hP⟩
    else v (Classical.choice hx)
  have he : ∀ z ∈ zeroLocus k (RingHom.ker q), ∀ P, ev z (q P) = eval z P := by
    intro z hz' P
    unfold ev
    rw [dif_pos hz']
    exact RingHom.liftOfSurjective_comp_apply q surj
      ⟨eval z, fun Q hQ => hz' Q hQ⟩ P
  obtain ⟨a,hn,hd,hcut⟩ := affine_weight (RingHom.ker q) d
  refine cover_non_dense lang hn t ht K (hk.trans (Nat.cast_le.mpr hd)) _ hcut
    ?_ q ev he base Z hz (fun x => (σ x).range ≤ T) ?_
  · rw [ker]
    exact affine_dominance ξ w hw W gen hne hg
  · intro x h
    exact fiber_coordinates _ K (σ x) (y x) T (stab x) (act x) h q surj (v x)
      (base x) (pull x) (c x) (coords x) (const x) _ (fun _ h' => h') ev he

end Q473Plus.Cad

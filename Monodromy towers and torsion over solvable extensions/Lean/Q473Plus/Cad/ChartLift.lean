import Q473Plus.Cad.AffineTower
import Q473Plus.Cad.ChartClasses
open UniformBombieriLang.BirationalTypes
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set
namespace Q473Plus.Cad
variable {k L : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] {n m : ℕ}
    {R S X G : Type} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [Group G]

theorem chart_lift (t : Set k)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k) [IsGalois K k]
    (d : ℕ) (hk : Module.rank (IntermediateField.adjoin ℚ t) K ≤ d)
    (ξ : Fin n → L) (w : Fin m → L) (hw : ∀ i, ∃ a b : MvPolynomial (Fin n) k,
      aeval ξ b ≠ 0 ∧ w i = aeval ξ a / aeval ξ b)
    (W : IntermediateField k L) (gen : W = IntermediateField.adjoin k (Set.range w))
    (hne : W ≠ ⊥) (hg : GeneralType k W)
    (q : MvPolynomial (Fin n) k →+* S) (surj : Function.Surjective q)
    (ker : RingHom.ker q = RingHom.ker (aeval (R := k) ξ))
    (base : X → R →+* k) (M : X → Subgroup G) (T : Subgroup G)
    (fiber : ∀ x, ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B)
      (_ : MulAction G (B →ₐ[K] k)) (y : B →ₐ[K] k) (σ : (k ≃ₐ[K] k) →* G)
      (v : S →+* k) (c : Fin n → B),
      σ.range ≤ M x ∧ (∀ g : G, g ∈ T ↔ g • y = y) ∧
      (∀ ω : k ≃ₐ[K] k, ∀ b, ω (y b) = (σ ω • y) b) ∧
      (∀ r, v (algebraMap R S r) = base x r) ∧
      (∀ i, v (q (MvPolynomial.X i)) = y (c i)) ∧ (∀ a, v (q (C a)) = a)) :
    ∃ (a : ℕ) (Y : Set (Fin n → k)) (ev : (Fin n → k) → S →+* k),
      n ≤ a ∧ Module.rank (IntermediateField.adjoin ℚ t) K ≤ a ∧
      CutOutInWeight a Y ∧ (∃ e, Dominates e Y) ∧
      (∀ y ∈ Y, ∀ P, ev y (q P) = eval y P) ∧
      ∀ x, M x ≤ T → ∃ y ∈ points (K : Set k) Y,
        ∀ r, ev y (algebraMap R S r) = base x r := by
  classical
  have nonempty : (zeroLocus k (RingHom.ker q)).Nonempty := by
    by_contra h
    have hp : RingHom.ker q ≠ ⊤ := (RingHom.ker_isPrime q).ne_top
    apply hp
    haveI : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
    have eq : vanishingIdeal k (zeroLocus k (RingHom.ker q)) = ⊤ := by
      rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact top_unique (fun P _ z hz => (Set.notMem_empty z hz).elim)
    rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at eq
  obtain ⟨u,hu⟩ := nonempty
  let ev := fun z : Fin n → k =>
    if hz : z ∈ zeroLocus k (RingHom.ker q) then
      q.liftOfSurjective surj ⟨eval z, fun P hP => hz P hP⟩
    else q.liftOfSurjective surj ⟨eval u, fun P hP => hu P hP⟩
  have he : ∀ z ∈ zeroLocus k (RingHom.ker q), ∀ P, ev z (q P) = eval z P := by
    intro z hz P
    unfold ev
    rw [dif_pos hz]
    exact RingHom.liftOfSurjective_comp_apply q surj ⟨eval z, fun Q hQ => hz Q hQ⟩ P
  obtain ⟨a,hn,hd,hcut⟩ := affine_weight (RingHom.ker q) d
  refine ⟨a,_,ev,hn,hk.trans (Nat.cast_le.mpr hd),hcut,?_,he,?_⟩
  · rw [ker]
    exact affine_dominance ξ w hw W gen hne hg
  · intro x h
    obtain ⟨B,cr,alg,act,y,σ,v,c,inc,stab,action,pull,coords,const⟩ := fiber x
    exact fiber_coordinates _ K σ y T stab action (inc.trans h) q surj v
      (base x) pull c coords const _ (fun _ h' => h') ev he
end Q473Plus.Cad

import Q484.Projection.ShiftRelation
import Q484.Projection.ShiftGraph
import Q484.Projection.ShiftData

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddChange MvPolynomial
open scoped CategoryTheory.MonObj
namespace Q484.Projection
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
variable {I T K : Type} [Field K] [Fintype I] [Fintype T] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space I K) (i : I)
    {D : Over (Spec (.of K))} (j : D ⟶ A.variety) (k l : T → I)


theorem shiftGeometry [Nonempty T] (d : ShiftUniversal A e (Sum.elim k l)) :
    ∃ G, ShiftRelation (A := A) e k l G := by
  classical
  let q := Ideal.Quotient.mkₐ K d.J
  obtain ⟨G,hG⟩ := shiftGraph A (fun r => d.u (Sum.inl r)) (fun r => d.u (Sum.inr r))
  refine ⟨G.comap q.toRingHom, ?_⟩
  intro F _ _ w
  constructor
  · intro hw
    have hker : d.J ≤ RingHom.ker (aeval w : MvPolynomial ((T ⊕ T) × I) K →ₐ[K] F).toRingHom := by
      intro p hp
      apply hw p
      change Ideal.Quotient.mk d.J p ∈ G
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
      exact G.zero_mem
    let φ := Ideal.Quotient.liftₐ d.J (aeval w) hker
    have hφ : G ≤ RingHom.ker φ.toRingHom := by
      intro p hp
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective p
      exact hw p hp
    obtain ⟨x,hx⟩ := (hG F φ).mp hφ
    let t : T → A.pointsOver F := fun r => Additive.ofMul (chartPull φ ≫ d.u (Sum.inr r))
    have ht (r : T) : ∃ h : (t r).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (l r),
        ∀ a, pivotRatios e (l r) (t r) h a = w (Sum.inr r,a) := by
      obtain ⟨h,he⟩ := d.recover F φ (Sum.inr r)
      refine ⟨h, fun a => (he a).trans ?_⟩
      exact aeval_X w _
    have hy (r : T) : ∃ h : (t r+x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (k r),
        ∀ a, pivotRatios e (k r) (t r+x) h a = w (Sum.inl r,a) := by
      have heq : Additive.ofMul (chartPull φ ≫ d.u (Sum.inl r)) = t r + x := hx r
      rw [← heq]
      obtain ⟨h,he⟩ := d.recover F φ (Sum.inl r)
      refine ⟨h, fun a => (he a).trans ?_⟩
      exact aeval_X w _
    choose ht₀ ht₁ using ht
    choose hy₀ hy₁ using hy
    refine ⟨t,x,ht₀,hy₀,?_⟩
    funext p
    rcases p with ⟨r|r,a⟩
    · exact (hy₁ r a).symm
    · exact (ht₁ r a).symm
  · rintro ⟨t,x,ht,hy,rfl⟩
    let u : T ⊕ T → A.pointsOver F := Sum.elim (fun r => t r + x) t
    have hu : ∀ r, (u r).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (Sum.elim k l r) := by
      rintro (r|r)
      · exact hy r
      · exact ht r
    obtain ⟨φ,hφ,hpt⟩ := d.lift F u hu
    have hg : G ≤ RingHom.ker φ.toRingHom := by
      apply (hG F φ).mpr
      refine ⟨x, fun r => ?_⟩
      rw [hpt, hpt]
      rfl
    intro p hp
    have hv := hφ p
    have he : (fun a : (T ⊕ T) × I => pivotRatios e (Sum.elim k l a.1) (u a.1) (hu a.1) a.2) =
        (Sum.elim (fun a : T × I => pivotRatios e (k a.1) (t a.1 + x) (hy a.1) a.2)
          (fun a : T × I => pivotRatios e (l a.1) (t a.1) (ht a.1) a.2)) ∘ shiftSplit := by
      funext a
      rcases a with ⟨r|r,b⟩ <;> rfl
    rw [he] at hv
    exact hv.symm.trans (hg hp)

end Q484.Projection

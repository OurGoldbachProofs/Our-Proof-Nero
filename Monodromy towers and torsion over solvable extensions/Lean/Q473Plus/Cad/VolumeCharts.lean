import Q473Plus.Volume.LoopBoundary
import Q473Plus.Cad.TargetField
import Q473Plus.Volume.PluricanonicalGrowth
open UniformBombieriLang.BirationalTypes
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]


def VolumeCharts {A : Type} [Group A] (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (pt : X → C) (M : X → Subgroup A)
    (t : Set k)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    : Prop := ∀ Z : Closeds C, IsIrreducible (Z : Set C) →
      ∃ (U : Set C) (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Countable R)
        (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) (_ : CompactSpace G) (D : Subgroup G) (f : G →* A)
        (L : ↥(pt ⁻¹' ((Z : Set C) ∩ U)) → Subgroup G)
        (base : ↥(pt ⁻¹' ((Z : Set C) ∩ U)) → R →+* k),
        IsClosed (D : Set G) ∧ (∀ x, IsClosed (L x : Set G)) ∧
        (∀ x (g : G), ∃ y ∈ L x, y⁻¹ * g ∈ D) ∧
        (∀ x, ∃ a : A, M x.val = ((L x).map f).map (MulAut.conj a).toMonoidHom) ∧
        (∀ r : R, r ≠ 0 → ∃ V : Set C, IsOpen V ∧ ((Z : Set C) ∩ V).Nonempty ∧
          ∀ x, pt x ∈ (Z : Set C) ∩ V →
            ∃ h : pt x ∈ (Z : Set C) ∩ U, base ⟨x,h⟩ r ≠ 0) ∧
    (∀ T : ℕ → Subgroup G, Antitone T →
      (∀ j, IsClosed (T j : Set G)) → (∀ j, (T j).FiniteIndex) →
      (∀ j, ∀ g : G, ∃ y ∈ T j, y⁻¹ * g ∈ D) →
      Tendsto (fun j => ((T j).comap D.subtype).index) atTop atTop →
      ∃ v : ℕ → ℝ, Volume.LoopBoundary v ∧
      ∀ᶠ j in atTop,
      ∃ (n : ℕ) (S : Type) (_ : CommRing S) (_ : IsDomain S)
        (_ : Algebra R S) (_ : Module.Finite R S)
        (P : Type) (_ : Field P) (_ : Algebra k P)
        (ξ : Fin n → P) (W : IntermediateField k P)
        (q : MvPolynomial (Fin n) k →+* S),
        IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
        W.FG ∧ W ≠ ⊥ ∧ Volume.PluricanonicalGrowth k W (v j) ∧
        Function.Surjective q ∧ RingHom.ker q = RingHom.ker (aeval (R := k) ξ) ∧
    (∀ x, ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B)
      (_ : MulAction G (B →ₐ[K] k)) (y : B →ₐ[K] k) (σ : (k ≃ₐ[K] k) →* G)
      (v : S →+* k) (c : Fin n → B),
      σ.range ≤ L x ∧ (∀ g : G, g ∈ T j ↔ g • y = y) ∧
      (∀ ω : k ≃ₐ[K] k, ∀ b, ω (y b) = (σ ω • y) b) ∧
      (∀ r, v (algebraMap R S r) = base x r) ∧
      (∀ i, v (q (MvPolynomial.X i)) = y (c i)) ∧ (∀ a, v (q (MvPolynomial.C a)) = a)))

theorem VolumeCharts.toTower {A : Type} [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (charts : VolumeCharts p I pt M t K)
    :
    TowerCharts p I pt M t K := by
  intro Z hz
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,tw⟩ := charts Z hz
  refine ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,?_⟩
  intro T hm ht hf hsur grow
  obtain ⟨v,boundary,stages⟩ := tw T hm ht hf hsur grow
  obtain ⟨j,stage,pos⟩ := (stages.and (eventually_lt_of_lt_liminf boundary.toBoundary.positive)).exists
  obtain ⟨n,S,cr,ds,alg,fin,P,fp,kp,ξ,W,q,gen,fg,ne,sec,surj,ker,fib⟩ :=
    stage
  have gt := (sec.toSections.sections (by simpa using pos)).general ((IntermediateField.fg_top_iff).mpr
    (IntermediateField.essFiniteType_iff.mpr fg))
  obtain ⟨m,w,hw,eq⟩ := target_coordinates ξ gen W gt
  exact ⟨j,n,m,S,cr,ds,alg,fin,P,fp,kp,ξ,w,W,q,hw,eq,ne,gt,surj,ker,fib⟩
end Q473Plus.Cad

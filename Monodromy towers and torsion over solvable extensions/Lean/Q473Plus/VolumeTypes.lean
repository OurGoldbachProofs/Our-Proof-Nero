import Q473Plus.Cad.VolumeCharts
import Q473Plus.Cad.VolumeCharts
import Q473Plus.Cad.ConfigurationClasses
import Q473Plus.ActualSpecializations
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]


def VolumeRealization {Y : Type} (M : Y → Subgroup Ambient)
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (t : Set k)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k) : Prop :=
  ∃ (I : Type) (_ : DecidableEq I) (_ : Fintype I)
    (C G ι : Type) (_ : TopologicalSpace C) (_ : NoetherianSpace C)
    (_ : Group G) (_ : _root_.Finite ι) (_ : MulAction G ι)
    (F Ω : Type) (_ : Field F) (_ : Field Ω) (_ : Algebra F Ω)
    (cfg : Y → C) (A : Cad.StalkAction G Ambient ι)
    (E : Y → IntermediateField F Ω) (σ : Y → (Ω ≃ₐ[F] Ω) →* G)
    (ρ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Ambient) (e : ∀ x, (E x →ₐ[F] Ω) ≃ ι),
    (∀ x, (ρ x).range = M x) ∧
    (∀ x, ∀ g : Ω ≃ₐ[F] Ω,
      e x (g.toAlgHom.comp (E x).val) = σ x g • e x (E x).val) ∧
    (∀ x, ∀ g : Ω ≃ₐ[E x] Ω,
      A.act (σ x (g.restrictScalars F)) (e x (E x).val) = ρ x g) ∧
    Cad.VolumeCharts p I cfg (fun x => (σ x).range) t K

theorem integralTypes_of_volume (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → Type) [∀ x, Field (k x)] [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* Ambient)
    (cont : ∀ x, Continuous (τ x))
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (lang : Uniform) (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (deg : X → ℕ) (bound : ∀ x, deg x ≤ d)
    (real : ∀ j : Fin (d+1), VolumeRealization
      (fun x : {x // deg x = j.val} => (τ x.val).range) t K)
    (fibres : ∀ i, ∃ (x : X) (E : IntermediateField (k x) (AlgebraicClosure (k x)))
      (_ : FiniteDimensional (k x) E), Module.finrank (k x) E ≤ d ∧
      ∃ b : Ambient, ((MulAut.conj b).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
        E.fixingSubgroup.map (τ x)) : IntegralTypes g d p := by
  have all : Cad.FiniteClasses (fun x => (τ x).range) univ := by
    apply Cad.degree_classes deg _ d bound
    intro j
    obtain ⟨I,di,fi,C,G,ι,tc,nc,gg,ff,act,F,Ω,f,o,alg,cfg,A,E,σ,ρ,e,eq,he,hc,charts⟩ := real j
    have h := Cad.configuration_classes p I cfg A E σ ρ e he hc lang t ht K (charts.toTower.toCharts r hr)
    rw [show (fun x => (ρ x).range) = (fun x => (τ x.val).range) from funext eq] at h
    exact h
  obtain ⟨S,fin,cover⟩ := all
  apply integralTypes_of_specializations analytic dual S fin
  intro i
  obtain ⟨x,E,fd,deg,b,hb⟩ := fibres i
  obtain ⟨H,hH,a,ha⟩ := cover x (Set.mem_univ x)
  change (τ x).range = _ at ha
  let f := (MulAut.conj a⁻¹).toMonoidHom.comp (τ x)
  have eq : f.range = H := by
    change ((MulAut.conj a⁻¹).toMonoidHom.comp (τ x)).range = H
    rw [MonoidHom.range_comp,ha,Subgroup.map_map]
    have inv : (MulAut.conj a⁻¹).toMonoidHom.comp (MulAut.conj a).toMonoidHom =
        MonoidHom.id Ambient := by ext y; simp [MulAut.conj_apply,mul_assoc]
    rw [inv,Subgroup.map_id]
  subst H
  have cf : Continuous f := by
    change Continuous (fun y => a⁻¹ * τ x y * (a⁻¹)⁻¹)
    exact (continuous_const.mul (cont x)).mul continuous_const
  refine ⟨_,hH,k x,inferInstance,inferInstance,E,fd,deg,f.rangeRestrict,f.rangeRestrict_surjective,cf.subtype_mk _,a⁻¹*b,?_⟩
  have prod : (MulAut.conj (a⁻¹*b)).toMonoidHom.comp (zarhinRep analytic i (dual i)) =
      (MulAut.conj a⁻¹).toMonoidHom.comp ((MulAut.conj b).toMonoidHom.comp
        (zarhinRep analytic i (dual i))) := by
    ext y
    simp [MulAut.conj_apply,mul_assoc]
  rw [prod,MonoidHom.range_comp,hb,Subgroup.map_map]
  rfl
end Q473Plus

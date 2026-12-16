import Q473Plus.Cad.EvaluationBlock
import Q473Plus.Cad.IncidenceOpen

open Set TopologicalSpace

namespace Q473Plus.Cad

variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Field k] [Field Ω] [Algebra k Ω]

structure EvaluationData (F : IntermediateField k Ω) (τ : (Ω ≃ₐ[F] Ω) →* Γ) where
  R : Type
  K : Type
  A : Type
  L : Type
  G : Type
  ι : Type
  [ringR : CommRing R]
  [fieldK : Field K]
  [charK : CharZero K]
  [algK : Algebra R K]
  [ringA : CommRing A]
  [algA : Algebra R A]
  [ft : Algebra.FiniteType R A]
  [dom : Nontrivial (TensorProduct R K A)]
  [fieldL : Field L]
  [algL : Algebra K L]
  [closedL : IsAlgClosed L]
  [galL : IsGalois K L]
  [groupG : Group G]
  [action : MulAction G ι]
  ρ : (L ≃ₐ[K] L) →* Γ
  surj : Function.Surjective ρ
  B : StalkAction G Γ ι
  σ : (Ω ≃ₐ[k] Ω) →* G
  e : (F →ₐ[k] Ω) ≃ ι
  equivariance : ∀ g : Ω ≃ₐ[k] Ω, e (g.toAlgHom.comp F.val) = σ g • e F.val
  comparison : ∀ g : Ω ≃ₐ[F] Ω, B.act (σ (g.restrictScalars k)) (e F.val) = τ g
  [idx : σ.range.FiniteIndex]
  functorial : ∀ (E : IntermediateField K L) [FiniteDimensional K E]
    (q : A →+* E), (∀ r, q (algebraMap R A r) = algebraMap K E (algebraMap R K r)) →
    ∃ lift : E.fixingSubgroup →* MulAction.stabilizer G (e F.val),
      ∀ h : E.fixingSubgroup, B.onBlock (e F.val) (lift h) = ρ h

theorem EvaluationData.open_image {F : IntermediateField k Ω}
    {τ : (Ω ≃ₐ[F] Ω) →* Γ} (data : EvaluationData F τ)
    (hc : IsClosed (τ.range : Set Γ)) : IsOpen (τ.range : Set Γ) := by
  rcases data with @⟨R,K,A,L,G,ι,r,f,c,a,s,b,t,d,l,j,u,v,g,m,ρ,hs,B,σ,e,he,hc',hi,h⟩
  exact B.evaluation_block (R := R) (A := A) ρ hs F σ τ e he hc' hc h

theorem incidence_specialization {C S X : Type} [TopologicalSpace C] [NoetherianSpace C]
    [TopologicalSpace S] [IrreducibleSpace S] (cfg : X → C) (pt : X → S)
    (F : X → IntermediateField k Ω) (τ : ∀ x, (Ω ≃ₐ[F x] Ω) →* Γ)
    (hc : ∀ x, IsClosed ((τ x).range : Set Γ))
    (step : ∀ Z : Closeds C, IsIrreducible (Z : Set C) →
      (∀ U : Set C, IsOpen U → ((Z : Set C) ∩ U).Nonempty →
        Dense (pt '' {x | ¬ IsOpen ((τ x).range : Set Γ) ∧ cfg x ∈ (Z : Set C) ∩ U})) →
      ∃ V : Set C, IsOpen V ∧ ((Z : Set C) ∩ V).Nonempty ∧
        ∀ x, cfg x ∈ (Z : Set C) ∩ V → Nonempty (EvaluationData (F x) (τ x))) :
    ∃ W : Set S, IsOpen W ∧ W.Nonempty ∧ ∀ x, pt x ∈ W → IsOpen ((τ x).range : Set Γ) := by
  apply incidence_open cfg pt (fun x => IsOpen ((τ x).range : Set Γ))
  intro Z hz hd
  obtain ⟨V,hv,hn,H⟩ := step Z hz hd
  refine ⟨V,hv,hn,fun x hx => ?_⟩
  obtain ⟨data⟩ := H x hx
  exact data.open_image (hc x)

end Q473Plus.Cad

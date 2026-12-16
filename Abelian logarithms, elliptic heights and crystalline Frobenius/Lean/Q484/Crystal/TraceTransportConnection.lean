import Q484.Crystal.TraceTransportMatrixHorizontal
import Q484.Crystal.TraceTransportDualLift

namespace Q484.Crystal
open TrivSqZeroExt
universe u
variable {R : Type u} [CommRing R] [Nontrivial R] {p n N : ℕ}
  [hp : Fact p.Prime] [Algebra ℤ_[p] R]
set_option maxHeartbeats 7500000
noncomputable section

def traceTransportVariation (A : WeierstrassCurve.Affine R) [A.IsElliptic]
    (hn : (p:R)^n = 0) (d : Derivation ℤ_[p] R R) :
    TraceFrobAction (splitPD (traceTransportPadicPD p R) R) (p^n)
      (A.map (algebraMap R (DualNumber R))) (A.map (splitGraph d)) 1 :=
  Classical.choice (trace_transport_dual_identity A (traceTransportPadicPD p R) hp.out hn
    (algebraMap R (DualNumber R)) (splitGraph d) (fun _ => rfl) (fun _ => rfl))

def traceTransportConnection (A : WeierstrassCurve.Affine R) [A.IsElliptic]
    (hn : (p:R)^n = 0) (d : Derivation ℤ_[p] R R) : Matrix (Fin 2) (Fin 2) R :=
  (traceTransportVariation A hn d).matrix.map TrivSqZeroExt.snd

theorem trace_transport_frob_horizontal (A W : WeierstrassCurve.Affine R)
    [A.IsElliptic] [W.IsElliptic] (hn : (p:R)^n = 0) (r : ℕ)
    (h₁ : W.a₁-A.a₁^(p^r) ∈ Ideal.span {(p:R)}) (h₂ : W.a₂-A.a₂^(p^r) ∈ Ideal.span {(p:R)})
    (h₃ : W.a₃-A.a₃^(p^r) ∈ Ideal.span {(p:R)}) (h₄ : W.a₄-A.a₄^(p^r) ∈ Ideal.span {(p:R)})
    (h₆ : W.a₆-A.a₆^(p^r) ∈ Ideal.span {(p:R)})
    (P : TraceFrobAction (traceTransportPadicPD p R) N A W (p^r))
    (d : Derivation ℤ_[p] R R) :
    P.matrix.map d = traceTransportConnection W hn d * P.matrix -
      P.matrix * traceTransportConnection A hn d := by
  let g := traceTransportPadicPD p R
  let v := splitGraph d
  let u := algebraMap R (DualNumber R)
  have hv : ∀ x, (v x).fst = x := fun _ => rfl
  have hu : ∀ x, (u x).fst = x := fun _ => rfl
  have pd := trace_transport_dp_square (PadicInt.dividedPowers p) g
    (trace_transport_p_ideal p R) (trace_transport_padic_compat p R) d
  obtain ⟨Fδ⟩ := trace_transport_dual_lift A W g hp.out hn r h₁ h₂ h₃ h₄ h₆ v v hv hv
  obtain ⟨F₀⟩ := trace_transport_dual_lift A W g hp.out hn r h₁ h₂ h₃ h₄ h₆ u u hu hu
  obtain ⟨H⟩ := trace_transport_dual_lift A W g hp.out hn r h₁ h₂ h₃ h₄ h₆ u v hu hv
  exact trace_matrix_horizontal hp.out hn v hv pd P Fδ F₀
    (traceTransportVariation A hn d) (traceTransportVariation W hn d) H

end
end Q484.Crystal

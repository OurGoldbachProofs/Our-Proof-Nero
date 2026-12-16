import Q484.Spectral.IncidentProduct
import Q484.Spectral.SystemBounds

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {s : ℕ}

def bitTensor (d t : ℕ) (k : Fin t) (i : Fin s) (B : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (x : ∀ u : ChainSites s, incidentBasis d (k, some i) u) : ℂ :=
  B (x (.inl 0) trivial) (x (.inl 1) trivial) (x (.inr i) rfl)

def dataTensor (d t : ℕ) (k : Fin t) (D : Fin d → Fin d → ℂ)
    (x : ∀ u : ChainSites s, incidentBasis d (k, none) u) : ℂ :=
  D (x (.inl 0) trivial) (x (.inl 1) trivial)

def bitValue (P : OrdinarySystem (ChainSites s)) (d t : ℕ) (k : Fin t) (i : Fin s)
    (B : Fin 2 → Fin 2 → Fin 2 → ℂ) : ℝ :=
  P.value (incidentBasis d (k, some i)) (bitTensor d t k i B)

def dataValue (P : OrdinarySystem (ChainSites s)) (d t : ℕ) (k : Fin t)
    (D : Fin d → Fin d → ℂ) : ℝ :=
  P.value (incidentBasis (s := s) d (k, none)) (dataTensor (s := s) d t k D)

def incidentFactor {d t : ℕ}
    (B : Fin t → Fin s → Fin 2 → Fin 2 → Fin 2 → ℂ)
    (D : Fin t → Fin d → Fin d → ℂ) :
    ∀ e : SharedEdge s t, ((i : ChainSites s) → incidentBasis d e i) → ℂ
  | (k, none) => dataTensor (s := s) d t k (D k)
  | (k, some i) => bitTensor d t k i (B k i)

private theorem sharedEdge_prod {t : ℕ} {M : Type} [CommMonoid M]
    (f : SharedEdge s t → M) :
    (∏ e, f e) = ∏ k, (∏ i, f (k, some i)) * f (k, none) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.prod_option]
  exact mul_comm _ _

theorem incidentMult {Ω : Type} (G : Ω → OrdinarySystem (ChainSites s)) (d t : ℕ)
    (ω : Ω) (B : Fin t → Fin s → Fin 2 → Fin 2 → Fin 2 → ℂ)
    (D : Fin t → Fin d → Fin d → ℂ) :
    systemValue G d t ω (identityEdgeProduct B D) =
      ∏ k, (∏ i, bitValue (G ω) d t k i (B k i)) * dataValue (G ω) d t k (D k) := by
  have h := incidentProduct (G ω) (incidentFactor B D)
  have he : identityEdgeProduct B D = fun x : ∀ i, siteBasis s d t i =>
      ∏ e, incidentFactor B D e (fun i => incidentEquiv s d t i (x i) e) := by
    funext x
    rw [sharedEdge_prod]
    rfl
  rw [he]
  exact h.trans (sharedEdge_prod (fun e : SharedEdge s t =>
    (G ω).value (incidentBasis d e) (incidentFactor B D e)))

end
end Q484.Spectral

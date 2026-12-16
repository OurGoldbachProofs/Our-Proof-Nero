import Q484.Compression.DownsetEval
import Q484.Compression.CollapsedRank

noncomputable section
namespace Q484.Compression

open Matrix

variable {σ U : Type*} [Fintype σ] [DecidableEq σ] [Fintype U] [DecidableEq U]

def expandCollapsed (full : Finset σ) (H : Matrix ↥full U ℂ)
    (v : ↥(fullᶜ) ⊕ U → ℂ) (i : σ) : ℂ :=
  (fromBlocks (1 : Matrix ↥(fullᶜ) ↥(fullᶜ) ℂ) 0 0 H).mulVec v
    ((splitCornerEquiv full).symm i)

theorem expandCollapsed_proper (full : Finset σ) (H : Matrix ↥full U ℂ)
    (v : ↥(fullᶜ) ⊕ U → ℂ) (i : ↥(fullᶜ)) :
    expandCollapsed full H v i.val = v (Sum.inl i) := by
  simp [expandCollapsed, splitCornerEquiv, Finset.mem_compl.mp i.property,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, ite_mul]

theorem expandCollapsed_full (full : Finset σ) (H : Matrix ↥full U ℂ)
    (v : ↥(fullᶜ) ⊕ U → ℂ) (i : ↥full) :
    expandCollapsed full H v i.val = H.mulVec (fun u => v (Sum.inr u)) i := by
  simp [expandCollapsed, splitCornerEquiv, i.property, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]

theorem expandCollapsed_intertwine (full : Finset σ) (H : Matrix ↥full U ℂ)
    (A : Matrix σ σ ℂ) (fa : ∀ i ∈ full, ∀ j, A i j = if i = j then 1 else 0)
    (v : ↥(fullᶜ) ⊕ U → ℂ) :
    A.mulVec (expandCollapsed full H v) =
      expandCollapsed full H ((collapsedSub full H A).mulVec v) := by
  let E := splitCornerEquiv full
  let D := fromBlocks (1 : Matrix ↥(fullᶜ) ↥(fullᶜ) ℂ) 0 0 H
  have h : A.submatrix E E * D = D * collapsedSub full H A := by
    unfold E
    rw [splitCorner_blocks full A fa]
    exact cornerCollapse_intertwine _ _ H
  funext i
  obtain ⟨j, rfl⟩ := E.surjective i
  change A.mulVec (fun k => D.mulVec v (E.symm k)) (E j) =
    D.mulVec ((collapsedSub full H A).mulVec v) (E.symm (E j))
  rw [E.symm_apply_apply, Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec]
  symm
  unfold Matrix.mulVec dotProduct
  exact Fintype.sum_equiv E _ _ (fun k => by simp only [submatrix_apply, E.symm_apply_apply])

variable {ι : Type*} [DecidableEq ι]

theorem collapsedDown_eval (S : Finset (Finset ι)) (ρ Δ : ι → ℂ)
    (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S)
    (full : Finset ↥S) (H : Matrix ↥full U ℂ)
    (fa : ∀ i ∈ full, ∀ j, cornerDownMatrix S ρ i j = if i = j then 1 else 0)
    (v : ↥(fullᶜ) ⊕ U → ℂ) :
    (∑ c : ↥S, (∏ i ∈ c.val, (ρ i + Δ i)) * expandCollapsed full H v c) =
      ∑ q : ↥S, (∏ i ∈ q.val, Δ i) * expandCollapsed full H
        ((collapsedSub full H (cornerDownMatrix S ρ)).mulVec v) q := by
  rw [cornerDown_eval S ρ Δ hS, expandCollapsed_intertwine full H _ fa]

end Q484.Compression

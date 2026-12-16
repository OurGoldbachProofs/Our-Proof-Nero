import Q484.Readout.DivisionFixed
import Q484.Readout.GlobalProducts
import Q484.Upper.Actual

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Stopping
open Q484.Geometry Q484.Main Q484.Readout Q484.Upper

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {N k : ℕ} [NeZero N] {I G E : Type} [Fintype I] [DecidableEq I]
  [Group G] [AddCommGroup E] [DistribMulAction G E]

theorem node_label_transport (label : (I → ZMod N) →+ E)
    (hi : Function.Injective label) (ho : ∀ t, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q)
    (S : AddSubgroup ((Fin k → Letter I) → ZMod N)) (g : G) :
    (∀ v, g • label v = label (torsionAction label hi ho g v)) ∧
    g • Q = Q + label (shiftLabel label ho Q hf g) ∧
    ∀ (x : Fin k → ℕ) (w : Fin k → I → ZMod N) (T : Fin k → I → I → ZMod N),
      ∃ (w' : Fin k → I → ZMod N) (T' : Fin k → I → I → ZMod N), (∀ i, g • (x i • Q + label (w i)) = x i • Q + label (w' i)) ∧
        (∀ i j, g • label (T i j) = label (T' i j)) ∧
        ((fun a => ∏ i, globalRow (x i) (w' i) (T' i) (a i)) ∈
          S.map (globalOrdered label hi ho Q hf k g).toAddEquiv.toAddMonoidHom ↔
        (fun a => ∏ i, globalRow (x i) (w i) (T i) (a i)) ∈ S) := by
  refine ⟨fun v => (label_torsionAction label hi ho g v).symm, ?_, ?_⟩
  · rw [label_shiftLabel]; abel
  intro x w T
  obtain ⟨w', T', hw, ht, he⟩ := globalOrdered_rows label hi ho Q hf k g x w T
  refine ⟨w', T', hw, ht, ?_⟩
  rw [← he]
  constructor
  · rintro ⟨v, hv, hv'⟩
    exact (globalOrdered label hi ho Q hf k g).injective hv' ▸ hv
  · exact fun hv => ⟨_, hv, rfl⟩

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L]
  [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] {A : AbelianVariety K}

theorem node_labels (X : VectorExtension A) (R : X.points) (Q : fieldRows X.total L)
    (hQ : N • towerPoints K L Ω X.total Q = restrictPoints X.total (fieldPointArrow K Ω) R)
    (label : (I → ZMod N) →+ fieldRows X.total L)
    (hi : Function.Injective label) (ho : ∀ t, N • t = 0 → ∃ v, label v = t)
    (e : Fin k → Letter I) (pool : Finset ℕ) [∀ l : ↥pool, Fact l.val.Prime]
    {aux : ℕ} (haux : aux ∣ N) (hdv : ∀ l : ↥pool, l.val ∣ N)
    (F : Set ((Fin k → Letter I) → ℤ))
    (B : ∀ l : ↥pool, Submodule (ZMod l.val) ((Fin k → Letter I) → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val F) (B l))
    (z : ∀ l : ↥pool, B l →ₗ[ZMod l.val] reducedEquationLattice l.val F)
    (r y : ℕ) (hr : 0 < r) (hy : 0 < y) (hp : ∀ l ∈ pool, y ≤ l) (g : L ≃ₐ[K] L) :
    let hf := divisionFixed X N R Q hQ
    let S := samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l))
    complementEvent (fun l : ↥pool => reducedEquationLattice l.val F) B hc
      (fun l => galOrdered (hdv l) label hi ho Q hf k) r g z →
    g ≠ 1 ∧ FrequencyBudget (S.map (globalOrdered label hi ho Q hf k g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions F).toAddSubgroup.map (reduceIntegral N)) (y ^ r) ∧
    (∀ v, g • label v = label (torsionAction label hi ho g v)) ∧
    g • Q = Q + label (shiftLabel label ho Q hf g) := by
  intro hf S hg
  have hb := actual_event_budget e pool haux hdv F B hc (globalOrdered label hi ho Q hf k)
    r z y hr hy hp g
  simp only [globalOrdered_reduce] at hb
  obtain ⟨hne, hbudget⟩ := hb hg
  obtain ⟨ht, hs, _⟩ := node_label_transport label hi ho Q hf S g
  exact ⟨hne, hbudget, ht, hs⟩

end Q484.Stopping


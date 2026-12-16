import Q484.General.DenseSelection
import Q484.Upper.Actual
import Q484.Upper.LatticeRegisters
import Q484.Height.WordReduction

namespace Q484.JointCrystal
open Q484.Main (sampledIndex integralSolutions)
open Q484.Crystal Q484.Height Q484.Stopping Q484.Upper Q484.General Q484.Scales
open scoped Classical
set_option maxHeartbeats 2400000

theorem curveBoxSampling {I J Γ : Type} [Group Γ] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {k : ℕ} {e : MarkWord I J k} {x : MarkWord I J k → ℂ}
    {initial : Set (MarkWord I J k → ℤ)} {p b d n j q : ℕ} {pool : Finset ℕ}
    [∀ l : ↥pool, Fact l.val.Prime]
    (sel : DenseSelectedAt e x initial k p b d n j q pool) :
    let F := stageSystem x initial d (level b d) (cutoff b) n j
    let m := sampledIndex F pool q
    let N := m^k
    ∀ [NeZero N] (haux : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N)
      (B : ∀ l : ↥pool, Submodule (ZMod l.val) (MarkWord I J k → ZMod l.val))
      (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val F) (B l))
      (z : ∀ l : ↥pool, B l →ₗ[ZMod l.val] reducedEquationLattice l.val F),
    let S := samplingSubgroup e pool haux hd (fun l => pulledGraph (hc l) (z l))
    S.index = m ∧ ¬ p ∣ m ∧ (∀ [Fintype S], sampledBounds x m k N S) ∧
    ∀ (ρ : Γ →* CoordinateAut (Col I J) N) (g : Γ) (r y : ℕ),
      0 < r → 0 < y → (∀ l ∈ pool, y ≤ l) →
      let σ := wordRepresentation k ρ
      let Sg := S.map (σ g).toAddEquiv.toAddMonoidHom
      Sg.index = m ∧
      (complementEvent (fun l : ↥pool => reducedEquationLattice l.val F) B hc
        (fun l => reduceRepresentation (hd l) σ) r g z →
        g ≠ 1 ∧ FrequencyBudget Sg ((integralSolutions F).toAddSubgroup.map (reduceIntegral N)) (y^r)) := by
  intro F m N hn haux hd B hc z S
  obtain ⟨_,_,_,_,_,_,_,_,run⟩ := sel.sampling
  obtain ⟨hi,hp,hb⟩ := run _ (fun l => pulledGraph_complement (hc l) (z l))
  refine ⟨hi,hp,by intro inst; exact hb,?_⟩
  intro ρ g r y hr hy hl σ Sg
  exact ⟨(latticeIndex S (σ g).toAddEquiv).trans hi,
    actual_event_budget e pool haux hd F B hc σ r z y hr hy hl g⟩

end Q484.JointCrystal


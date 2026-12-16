import Q484.Stopping.SelectedNodeColumns
import Q484.Upper.Actual
import Q484.Upper.LatticeRegisters
import Q484.Upper.BoxSelectedTower

namespace Q484.Main
open Q484.Stopping Q484.Criterion Q484.Scales Q484.Upper Q484.Readout
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

/-- The integral basis is fixed before drawing the complement. Every conjugate
uses its reduction, and all the conjugate lattices have the same index. -/
theorem register_event {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ}
    {p b d n j q : ℕ} (hs : SelectedAt k τ U v p b d n j q) :
    let F := stageSystem k τ U v d (level b d) (cutoff b) n j
    let P := primeWindowSet (window b n j)
    let m := sampledIndex F P q
    let N := m^k
    let e := fun _ : Fin k => (Sum.inl () : Letter ι)
    let κ := Fin k → Letter ι
    ∃ (w : ℕ) (A : Matrix κ (Fin w) ℤ) (D : Matrix (Fin w) κ ℤ),
      0 < w ∧ w ≤ d ∧ D * A = 1 ∧
      (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b n j) ∧
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) ∧
      (ColumnMap N A).range = (integralSolutions F).toAddSubgroup.map (reduceIntegral N) ∧
      ∀ [NeZero N] (haux : q ∣ N) (hd : ∀ l : ↥P, l.val ∣ N)
        (B : ∀ l : ↥P, Submodule (ZMod l.val) (κ → ZMod l.val))
        (hc : ∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (B l))
        (z : ∀ l : ↥P, B l →ₗ[ZMod l.val] reducedEquationLattice l.val F),
      let S := samplingSubgroup e P haux hd (fun l => pulledGraph (hc l) (z l))
      S.index = m ∧ ¬ p ∣ m ∧ (∀ [Fintype S], sampledBounds (sample k τ U v) m k N S) ∧
      ∀ (σ : CoordinateAut κ N),
        let Sg := S.map σ.toAddEquiv.toAddMonoidHom
        Sg.index = m ∧
        (FrequencyBudget Sg ((integralSolutions F).toAddSubgroup.map (reduceIntegral N))
            ((window b n j)^(Scales.count b n j)) ↔
          FrequencyBudget Sg (ColumnMap N A).range ((window b n j)^(Scales.count b n j))) := by
  intro F P m N e κ
  obtain ⟨w,A,D,hw,hd,hDA,hA,_,_,hQ,cols⟩ := selected_node_columns hs
  have hcol := (cols N).2
  refine ⟨w,A,D,hw,hd,hDA,hA,hQ,hcol,?_⟩
  intro nz haux hdv B hc z S
  obtain ⟨_,_,_,_,_,_,_,_,run⟩ := hs.sampling
  obtain ⟨hi,hp,hb⟩ := run _ (fun l => pulledGraph_complement (hc l) (z l))
  refine ⟨hi,hp,?_,?_⟩
  · intro inst
    exact hb
  · intro σ Sg
    refine ⟨(latticeIndex S σ.toAddEquiv).trans hi,?_⟩
    rw [hcol]

end Q484.Main

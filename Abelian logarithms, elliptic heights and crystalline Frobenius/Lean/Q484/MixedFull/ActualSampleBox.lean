import Q484.MixedFull.NodeRaw
import Q484.ChartPhysical.DivisionGridBox
import Q484.ChartPhysical.DivisionLeft
import Q484.Readout.NodeCenters
namespace Q484.Mixed
open Q484.ChartPhysical Q484.Local Q484.Main Q484.Readout Q484.Stopping
open Q484.Smooth Q484.Arch Q484.FourierCut
open scoped Classical Fin.CommRing
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {n N J m L H bits R : ℕ} [NeZero N] {F Vars : Type} [Field F]
local notation "A" => FullGrid (Fin n) N
local notation "d" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A

theorem actualSampleBox (τ : F →+* ℂ) (x₀ : Vars → F)
    (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (p : Equiv.Perm (Fin n → ZMod N)) (s : Equiv.Perm A)
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hp : ∀ x : G, flattenOne n N (nodeCenterPerm p (s (divisionGridEquiv n N x))) =
      residuePoint (g.val.mulVec x.toAdd))
    (raw : Matrix Y Y (MvPolynomial Vars F))
    (bad : Finset A) (hb : bad.card * R^40 ≤ Fintype.card A)
    {Ω : Set (Fin d → ℝ)} {η ε W : ℝ}
    (hε : (Fintype.card (JetIndex d J × Multiplicative A):ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    (htube : ∀ x ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Ωᶜ)
    (hgood : ∃ (f : (Fin d → ℂ) → ℂ) (a : Multiplicative A → (Fin d → ℕ) → F),
      raw.map (MvPolynomial.eval x₀) =
        shiftedJet (jetIndices d J) (globalJetOrder (Multiplicative A) d J) 1 a ∧
      retainedJets Ω η L H bits J (symbolDirections M) f ∧
      ∀ y : Multiplicative A, nodeCenterPerm p y.toAdd ∉ bad →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        τ (a y i) = holoMultiDeriv (symbolDirections M) i f
          (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm p y.toAdd)) j : ℂ)) /
            ∏ j, ((i j).factorial : ℂ)) :
    let e := divisionGridEquiv n N
    let basis := signedColumns J (fun x : G => Q484.FourierCut.gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧
      inv * (((waveShear (nodePerm d J e s) (pullNode e raw)).map (MvPolynomial.eval x₀)).map τ - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  intro e basis
  rw [pullNode_eval]
  obtain ⟨f,a,he,hjet,hg⟩ := hgood
  let chart := bad.map (nodeCenterPerm p).symm.toEmbedding
  have hc : chart.card * R^40 ≤ Fintype.card A := by
    unfold chart
    rw [Finset.card_map]
    exact hb
  have hcard : Fintype.card X = Fintype.card (JetIndex d J × Multiplicative A) :=
    Fintype.card_congr (Equiv.prodCongr (Equiv.refl _) (e.trans Multiplicative.ofAdd))
  have he' : raw.map (MvPolynomial.eval x₀) =
      shiftedJet (jetIndices d J) (globalJetOrder A d J) 1 (fun y => a (Multiplicative.ofAdd y)) := by
    rw [he]
    apply Matrix.ext
    intro i j
    simp only [shiftedJet, Matrix.of_apply,globalJetOrder,Equiv.coe_fn_mk,Equiv.Perm.one_apply]
    split_ifs <;> first | rfl | contradiction
  exact divisionGridBox τ g M V hVM hl hr hn hm (e.trans s) (nodeCenterPerm p)
    (flattenOne n N) hp _ _ he' chart bad hc hb f hjet (by rw [hcard]; exact hε) hW
    (keep := fun y => nodeCenterPerm p y ∉ bad)
    (fun y hy h => hy (Finset.mem_map.mpr ⟨_,h,(nodeCenterPerm p).symm_apply_apply y⟩))
    htube (fun y hy _ => hg (Multiplicative.ofAdd y) hy)

end Q484.Mixed

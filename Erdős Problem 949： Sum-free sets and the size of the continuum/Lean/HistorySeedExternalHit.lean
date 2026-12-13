import HistorySeedExternal
import HistorySeedExternalInstall
import CrossAvoid

namespace E949.External
open E949.Restriction E949.Restriction.Padding E949.Ranked E949.History
open scoped Classical

variable {ι α : Type} [LinearOrder α] [OrderBot α] {P Q : Piece ι}
    {K : Data ι α} {f : ↥P.coords → ↥Q.coords}
    {send : (↥P.coords → ℚ) → (↥Q.coords → ℚ)}
    {x y : ι → ℚ} {ξ ζ : ι} {R : Finset ι} {J : Set ι}

/-- The early group has root J. The finite global root R may be smaller.
    Avoidance of dangerous tests on R allows the cross-layer hit. -/
theorem Mirror.cross_hit (m : Mirror K P Q f send)
    (p : Valid K P) (q : Valid K Q)
    (clear : Clear K P Q) (high : High K P Q)
    (hx : Supported P.coords x) (hy : Supported Q.coords y)
    (correspond : send (pull Subtype.val x) = pull Subtype.val y)
    (s : CrossSeed K P Q x y ξ ζ R)
    (neg : x ∉ P.spectrum) (dbl : x+x ∉ P.spectrum)
    (priv : ξ ∉ J) (no : ¬ RootDanger K P x J R) :
    ∃ T, Valid K T ∧ Extends T P ∧ Extends T Q ∧ x+y ∈ T.spectrum := by
  obtain ⟨D⟩ := m.hasTwin clear high
  have subL : P.coords ⊆ (combine P Q).coords := Set.subset_union_left
  have subR : Q.coords ⊆ (combine P Q).coords := Set.subset_union_right
  have hl : Relabels (inL P Q) (pad P (combine P Q)) := labels subL
  have hr : Relabels (inR P Q ∘ f) (pad Q (combine P Q) ∘ send) :=
    m.ext.labels.compose (labels subR)
  have bl : Branch (frame K P) (frame K (combine P Q)) Set.univ (inL P Q) := inc_branch K subL
  have br : Branch (frame K P) (frame K (combine P Q)) Set.univ (inR P Q ∘ f) :=
    m.ext.branch.compose (inc_branch K subR) m.ext.injective (fun _ _ => Set.mem_univ _)
  have seed := m.external_seed D s hx hy correspond
  have avoid := m.avoid p D hx neg dbl (j := ⟨ξ,s.left.1⟩) priv s.useLeft s.low
    (fun i hi => s.root hi) no
  obtain ⟨cond,syn,hit,ls,rs⟩ := lemma_three (X := frame K P) (Y := frame K (combine P Q))
    p.2.2 D (m.copy clear high) hl hr bl br (pull Subtype.val x) seed avoid
  exact m.install_hit p q hx hy correspond _ cond syn hit ls rs

#print axioms Mirror.cross_hit
end E949.External

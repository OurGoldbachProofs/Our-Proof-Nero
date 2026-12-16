import Q484.Spectral.StationNode

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section
variable {Γ : Type*} {Δ : Set (ℝ × ℝ) → ℝ}

/-- ATG 1.1, equation (1.1), with arbitrary site and entry enumerations.
An anchor on each edge expresses agreement of all copies of its label. -/
def fullComparison (G : Γ → WholePlane Δ) : Prop :=
  ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < Δ (Set.range p))
    (D : S → Type) [∀ i, Fintype (D i)] (ι : Type) [Fintype ι]
    (e : ι ≃ (∀ i, D i)) (J : Type) [Fintype J]
    (support : J → Set S) (anchor : ∀ j, ↥(support j))
    (A : J → Type) [∀ j, Fintype (A j)] (_ : ∀ j, 0 < Fintype.card (A j))
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j)) (Y : ι → ℝ),
    (∀ x, (Y x : ℂ) = ∏ j, if ∀ i (h : i ∈ support j),
        read i (e x i) j h =
          read (anchor j).val (e x (anchor j).val) j (anchor j).property
      then 1 else 0) →
    exactComparison Y (fun X => ⨆ γ, Δ (Set.range p) *
      (log (((G γ).atSites S p hp ap).value D (fun x => (X (e.symm x) : ℂ))) / log 2))
      (sSup (Set.range fun ij : S × S => cartesianLength (p ij.1) (p ij.2)))
      (Δ (Set.range p))

theorem StationFamily.comparison_of_whole {s d : ℕ} {U : ℝ}
    (F : StationFamily s U Γ) (atg : fullComparison F.system) (hd : 0 < d) (t : ℕ) :
    F.comparison d t := by
  intro Y hY
  have pos (e : SharedEdge s t) : 0 < Fintype.card (edgeAlphabet d e) := by
    rcases e with ⟨k, _ | i⟩
    · rw [edgeAlphabet_card_none]
      exact hd
    · rw [edgeAlphabet_card_some]
      norm_num
  refine atg (ChainSites s) (chainPosition s U) (chainPosition_injective F.hs F.hu F.hsU)
    F.bounds.1 (siteBasis s d t) (ChainEntries s d t) (groupLegs s d t)
    (SharedEdge s t) edgeSupport (fun _ => ⟨.inl 0, trivial⟩)
    (edgeAlphabet d) pos (incidentEquiv s d t) Y ?_
  intro x
  rw [hY]
  unfold sharedLabelProduct
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold edgeAgreement
  split_ifs <;> first | rfl | contradiction

end
end Q484.Spectral

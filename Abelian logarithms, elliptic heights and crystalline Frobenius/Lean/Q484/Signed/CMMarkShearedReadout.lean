import Q484.Signed.CMMarkShearedFrame
import Q484.HeightGrid.MarkWord

namespace Q484.Signed
open Q484.Crystal Q484.HeightGrid

variable {K F I T Y : Type} [NormedField K] [IsUltrametricDist K] [Field F] [NumberField F]
    [Fintype (Col I T)] [DecidableEq (Col I T)]
    {c : I → F} {φ : MvPolynomial (MarkParam I T) F →+* K}
    {R : MarkParam I T → ℝ} {base N factor cut d j : ℕ}

theorem cm_mark_sheared_readout (i : T → I) (n : K) (l : I → Fin 2 → K)
    (g χ q : T → K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (S : Finset (Col I T → ℕ)) (J : ℕ) (A : ℝ)
      (M : Matrix ↥S Y K), 0 ≤ A → (∀ t ∈ S, ∑ k, t k ≤ J) →
      MatrixExpansion c φ R base N factor cut d j A M →
      ∃ U : Type, ∃ P : ↥S → Y → MarkSeries I T F U,
        (∀ t y, (P t y).layerIntegral c base N factor cut d j) ∧
        (∀ t y h, h ≤ cut → ∀ a ∈ (P t y).terms h, ((P t y).jet h a).totalDegree ≤ d) ∧
        ∀ (u : ↥S) (y : Y), ‖M u y - cmShearedCut (fun h k => ∑ t ∈ S,
          (if ht : t ∈ S then φ ((P ⟨t,ht⟩ y).layer c h) else 0) *
            cmShearEntry (cmShearPolynomial i n l g χ q) t u.val k) J cut‖ ≤
          A * B^J * (1/2 : ℝ)^(cut+1-2*J) := by
  classical
  obtain ⟨B,hB,hframe⟩ := cm_mark_sheared_frame i n l g χ q
  refine ⟨B,hB,?_⟩
  intro S J A M hA hS hM
  obtain ⟨U,P,hp,hb,_,hd,hi⟩ := hM
  refine ⟨U,P,hi,hd,?_⟩
  intro u y
  let a := fun h (t : Col I T → ℕ) =>
    if ht : t ∈ S then φ ((P ⟨t,ht⟩ y).layer c h) else 0
  refine hframe S a J cut A (1/2) hA (by norm_num) (by norm_num) hS ?_
    u.val u.property (M u y) ?_
  · intro h t ht
    simpa only [a,dif_pos ht] using hb ⟨t,ht⟩ y h
  · simpa only [a,dif_pos u.property] using hp u y

end Q484.Signed

import Q484.ChartPhysical.PaperBoxOutput
import Q484.ChartPhysical.PaperBoxFourier
import Q484.ChartPhysical.PaperBoxBasis
import Q484.PositiveSection.RegisterPhysicalConstants

namespace Q484.ChartPhysical
open Q484.Arch Q484.Smooth Q484.Readout Q484.Main Q484.FourierCut Q484.PositiveSection
open scoped Classical Fin.CommRing
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
variable {n N J m L H bits cc : ℕ} [NeZero N] {Γ E F : Type} [Group Γ] [AddCommGroup E]
    [DistribMulAction Γ E] [Field F]
local notation "d" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "G" => Multiplicative (FullGrid (Fin n) N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × FullGrid (Fin n) N

def OriginalGrid (L bits cc : ℕ) (R P T W B a : ℝ)
    (τ : F →+* ℂ) (perm : Equiv.Perm (FullGrid (Fin n) N))
    (v : Fin d → Fin d → ℂ) (good : Matrix Y Y F → Prop) : Prop :=
    let point := fun y : G => Q484.FourierCut.gridPoint (flattenOne n N (perm y.toAdd))
    let V := signedColumns J point v (frequency (N := N) (fun i : JetIndex d J => i.val))
    let s := frameLog d N J B
    ∃ U : Matrix I X ℂ, U * V = 1 ∧ V * U = 1 ∧
      (∀ i j, ‖U i j‖ ≤ Real.exp (3*J*s)) ∧ (∀ i j, ‖V i j‖ ≤ Real.exp (J*s)) ∧
      ∀ raw corr : Matrix X X F, good raw →
        ((1-corr).rank : ℝ) * R^31 ≤ (Fintype.card X:ℝ) * (2*(cc:ℝ)) →
        (∀ i j, ‖τ ((raw*corr) i j)‖ ≤ a) →
        OriginalBox L bits cc R P T W a (Real.exp (3*J*s)) (Real.exp (J*s))
          ((raw*corr).map τ) U V

theorem originalGrid (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q) (g : Γ)
    (M D : Matrix (Fin d) (Fin d) ℂ) (hDM : D * M = 1)
    {B : ℝ} (hB : 1 ≤ B) (hM : ∀ i j, ‖M i j‖ ≤ B) (hD : ∀ i j, ‖D i j‖ ≤ B)
    {R P T W a : ℝ} (ha : 0 ≤ a) (hR : 0 < ⌊R⌋₊)
    (hl : 0 < L) (hn : L * ⌊R⌋₊ ^ 40 ≤ N) (hm : L ≤ m^2)
    (hε : (Fintype.card X:ℝ) * (1/2:ℝ)^bits ≤ (2:ℝ)^(-P*R^T))
    (hmain : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    (τ : F →+* ℂ) (chart cut : Finset (FullGrid (Fin n) N))
    {keep : FullGrid (Fin n) N → Prop} {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hchart : chart.card * ⌊R⌋₊^40 ≤ Fintype.card (FullGrid (Fin n) N))
    (hcut : cut.card * ⌊R⌋₊^40 ≤ Fintype.card (FullGrid (Fin n) N))
    (hsep : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Ωᶜ)
    (hkeep : ∀ x ∉ chart, keep x)
    (good : Matrix Y Y F → Prop) :
    let v := symbolDirections M
    let perm := fullGridPerm label hi ho Q hf g
    (∀ Z, good Z → ∃ (f : (Fin d → ℂ) → ℂ) (b : FullGrid (Fin n) N → (Fin d → ℕ) → F),
      Z = shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J) 1 b ∧
      retainedJets Ω η L H bits J v f ∧
      ∀ x, keep x → 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N (perm x))) Ωᶜ →
      ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        τ (b x i) = holoMultiDeriv v i f
          (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (perm x)) j : ℂ)) /
            ∏ j, ((i j).factorial : ℂ)) →
    OriginalGrid L bits cc R P T W B a τ perm v good := by
  intro v perm run
  obtain ⟨U,hUV,hVU,hU,hV⟩ := paperBoxBasis label hi ho Q hf g J M D hDM hB hM hD
  unfold OriginalGrid
  intro pt V s
  refine ⟨U,hUV,hVU,hU,hV,?_⟩
  intro raw corr hraw hc hA
  obtain ⟨f,b,hZ,hr,hgood⟩ := run raw hraw
  obtain ⟨c,hcoeff,D₁,E₁,he,hd,hE⟩ :=
    paperBoxFourier τ perm chart cut hsep hkeep hgood hZ hr
  have hb : (chart.card + cut.card) * ⌊R⌋₊^40 ≤ 2 * Fintype.card G := by
    rw [Nat.add_mul,two_mul]
    exact (Nat.add_le_add hchart hcut).trans_eq (congrArg (fun a : ℕ => a + a)
      (Fintype.card_congr (Multiplicative.ofAdd : FullGrid (Fin n) N ≃ G)))
  let point := fun y : G => Q484.FourierCut.gridPoint (flattenOne n N (perm y.toAdd))
  have hout := paperBoxRank τ point v hl hR hn hm raw corr c hcoeff D₁ E₁ he hd hE U hUV
    ha (Real.exp_pos _).le (Real.exp_pos _).le hA hU hV
  refine originalBox hR hb (cc := cc) ?_ hε hmain hUV ?_ hout
  · have hdec : (fun a b : X => Classical.propDecidable (a = b)) =
        (fun a b : X => instDecidableEqProd a b) := Subsingleton.elim _ _
    rw [hdec] at hc
    exact hc
  · refine hVU.trans ?_
    ext i j
    by_cases he : i = j <;> simp [Matrix.one_apply,he]

#print axioms originalGrid
end Q484.ChartPhysical

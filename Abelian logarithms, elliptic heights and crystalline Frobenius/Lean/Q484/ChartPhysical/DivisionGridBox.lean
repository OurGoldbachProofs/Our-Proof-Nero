import Q484.MixedFull.DivisionPhysicalBox
namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A

theorem divisionGridBox (τ : F →+* ℂ) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (e : G ≃ A) (perm : Equiv.Perm A) (flat : A → Fin d → Fin N)
    (hp : ∀ x : G, flat (perm (e x)) = residuePoint (g.val.mulVec x.toAdd))
    (raw : Matrix Y Y F) (a : A → (Fin d → ℕ) → F)
    (he : raw = shiftedJet (jetIndices d J) (globalJetOrder A d J) 1 a)
    (chart cut : Finset A) {keep : A → Prop}
    (hc : chart.card * R^40 ≤ Fintype.card A) (ht : cut.card * R^40 ≤ Fintype.card A)
    {Ω : Set (Fin d → ℝ)} {η ε W : ℝ}
    (f : (Fin d → ℂ) → ℂ) (hjet : retainedJets Ω η L H bits J (symbolDirections M) f)
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    (hk : ∀ x ∉ chart, keep x)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat x)) Ωᶜ)
    (hg : ∀ x, keep x → 3 * η ≤ Metric.infDist (gridPoint (flat (perm x))) Ωᶜ →
      ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        τ (a x i) = holoMultiDeriv (symbolDirections M) i f
          (fun j => (gridPoint (flat (perm x)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) :
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    let basis := signedColumns J (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * ((raw.submatrix p p).map τ - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  intro p basis
  let bad := chart.map e.symm.toEmbedding ∪ cut.map (e.trans perm).symm.toEmbedding
  have hb : bad.card * R^31 ≤ 2 * Fintype.card G := by
    have hh : bad.card ≤ chart.card + cut.card := by
      refine (Finset.card_union_le _ _).trans ?_
      simp only [Finset.card_map,le_refl]
    refine (Nat.mul_le_mul hh (Nat.pow_le_pow_right hr (by decide : 31 ≤ 40))).trans ?_
    rw [Nat.add_mul,two_mul,Fintype.card_congr e]
    exact Nat.add_le_add hc ht
  let point := fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd))
  have hpt : ∀ x ∉ bad, 3 * η ≤ Metric.infDist (point x) Ωᶜ := by
    intro x hx
    unfold point
    rw [← hp]
    apply htube
    intro h
    exact hx (Finset.mem_union_right _ (Finset.mem_map.mpr
      ⟨_,h,(e.trans perm).symm_apply_apply x⟩))
  have hgood : ∀ x ∉ bad, ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
      τ (a (e x) i) = holoMultiDeriv (symbolDirections M) i f
        (fun j => (point x j : ℂ)) / ∏ j, ((i j).factorial : ℂ) := by
    intro x hx
    have hs := hpt x hx
    unfold point at hs ⊢
    rw [← hp] at hs ⊢
    exact hg _ (hk _ (fun h => hx (Finset.mem_union_left _ (Finset.mem_map.mpr
      ⟨_,h,e.symm_apply_apply x⟩)))) hs
  have hz : raw.submatrix p p =
      shiftedJet (jetIndices d J) (globalJetOrder G d J) (Equiv.refl G) (fun x => a (e x)) := by
    rw [he]
    ext i j
    simp [p,shiftedJet,globalJetOrder]
  let K := ∑ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi)
  obtain ⟨inv,hi,_⟩ := divisionInverse J g M V hVM
  exact fourier_box τ point (symbolDirections M) hl hr hn hm _ _ bad f
    (show 0 ≤ K by unfold K; positivity)
    (fun i => Finset.single_le_sum (f := fun i => (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi))
      (fun _ _ => by positivity) (Finset.mem_univ i))
    hz hjet hpt hgood (division_box_rank J bad hr hb) hε hW inv hi

#print axioms divisionGridBox
end Q484.ChartPhysical

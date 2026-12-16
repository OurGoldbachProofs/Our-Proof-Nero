import Q484.MixedFull.SignedSample
import Q484.CompareFull.ExpandAlphabet
import Q484.FourierCut.GridPhysical
import Q484.Readout.FullGridPerm

namespace Q484.ChartPhysical
open Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut
open scoped Classical Fin.CommRing Matrix
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def divisionGridEquiv (n N : ℕ) [NeZero N] :
    Multiplicative (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ZMod N) ≃
      FullGrid (Fin n) N :=
  (frequencyEquiv (divisionQ (N := N) (d := Fintype.card (Fin 1 × Letter (Fin n))) ((),()))
    (divisionQ_bijective ((),()))).trans (flattenOne n N).symm

def divisionJetEquiv (n N J : ℕ) [NeZero N] :=
  Equiv.prodCongr (Equiv.refl (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) J))
    (divisionGridEquiv n N)

variable {n N J k m : ℕ} [NeZero N] {β F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
local notation "d" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "Y" => JetIndex d J × FullGrid (Fin n) N
local notation "X" => JetIndex d J × G
variable (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))

include hζ in
theorem divisionLeftIdeal (χ : G → G →* Fˣ)
    (hχ : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (r : Fin k × β) (w : BoundedFrequency d m) (J : ℕ) :
    (shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J) 1
      (physicalJet (N := N) (flattenShift n) period t mark (-w.val))).submatrix
        (divisionJetEquiv n N J) (divisionJetEquiv n N J) =
      frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
        (fun _ => shiftBasisMatrix (flattenShift n) period t mark) J r w := by
  let u := fun i => -(w.val i : ZMod N)
  let q : G ≃ (Fin d → ZMod N) := Equiv.ofBijective (divisionQ r) (divisionQ_bijective r)
  have hq : (q.symm u).toAdd = u := q.apply_symm_apply _
  have hp (g : G) (a : Fin d → ℕ) :
      physicalJet (flattenShift n) period t mark (-w.val) (divisionGridEquiv n N g) a =
        τ (globalShiftChar χ (divisionQ r) (divisionQ_bijective r) u g : F) *
          ∏ i, (shiftBasisMatrix (flattenShift n) period t mark *ᵥ
            (fun j => -(w.val j : ℂ))) i ^ a i / ((a i).factorial : ℂ) := by
    have hpoint : flattenOne n N (divisionGridEquiv n N g) = residuePoint g.toAdd :=
      (flattenOne n N).apply_symm_apply _
    have hc : τ (globalShiftChar χ (divisionQ r) (divisionQ_bijective r) u g : F) =
        ZMod.stdAddChar (dotProduct u g.toAdd) := by
      change τ (χ (q.symm u) g : F) = _
      rw [hχ, hq, map_pow, divisionRoot_exp τ ζ hζ, shiftStandard]
    rw [← grid_physical_mode, hpoint, residuePhase, symbolDirections_mulVec, hc]
    simp only [Pi.neg_apply, Int.cast_neg, u]
  apply Matrix.ext
  rintro ⟨i,x⟩ ⟨j,y⟩
  change (if divisionGridEquiv n N x = divisionGridEquiv n N y ∧ j.val ≤ i.val then
      physicalJet (flattenShift n) period t mark (-w.val)
        (divisionGridEquiv n N y) (i.val - j.val) else 0) =
    (if x = y ∧ j.val ≤ i.val then
      τ (globalShiftChar χ (divisionQ r) (divisionQ_bijective r) u y : F) *
        ∏ a, (shiftBasisMatrix (flattenShift n) period t mark *ᵥ
          (fun b => -(w.val b : ℂ))) a ^ ((i.val - j.val) a) /
            (((i.val - j.val) a).factorial : ℂ) else 0)
  simp only [(divisionGridEquiv n N).injective.eq_iff, hp]

variable {K E : Type} [Field K] [Algebra K F] [AddCommGroup E] [DistribMulAction (F ≃ₐ[K] F) E]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ y : E, N • y = 0 → ∃ v, label v = y)
    (Q : E) (hf : ∀ σ : F ≃ₐ[K] F, σ • (N • Q) = N • Q)

include hζ in
theorem divisionLeft (χ : G → G →* Fˣ)
    (hχ : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (r : Fin k × β) (w : BoundedFrequency d m) (raw : Matrix Y Y F)
    {bad : ℕ} {ε : ℝ}
    (hphys : ∀ σ : F ≃ₐ[K] F, ∃ D B : Matrix Y Y ℂ,
      raw.map (τ.comp σ.toRingEquiv.toRingHom) =
        shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J) 1
          (fun x => physicalJet (flattenShift n) period t mark (-w.val)
            (fullGridPerm label hi ho Q hf σ x)) + D + B ∧
      D.rank ≤ bad ∧ ∀ i j, ‖B i j‖ ≤ ε) :
    let e := divisionJetEquiv n N J
    ∃ D B : Matrix X X ℂ, (raw.submatrix e e).map τ =
      frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
        (fun _ => shiftBasisMatrix (flattenShift n) period t mark) J r w + D + B ∧
      D.rank ≤ bad ∧ ∀ i j, ‖B i j‖ ≤ ε := by
  intro e
  obtain ⟨D,B,h,hD,hB⟩ := hphys 1
  have ht : τ.comp (1 : F ≃ₐ[K] F).toRingEquiv.toRingHom = τ := RingHom.ext (fun _ => rfl)
  simp only [ht, map_one, Equiv.Perm.one_apply] at h
  refine ⟨D.submatrix e e,B.submatrix e e,?_,by rw [Matrix.rank_submatrix]; exact hD,
    fun i j => hB (e i) (e j)⟩
  rw [← divisionLeftIdeal period t mark τ ζ hζ χ hχ r w J]
  exact congrArg (fun A : Matrix Y Y ℂ => A.submatrix e e) h

include hζ in
theorem divisionLeftFamily (k : ℕ) (β : Type)
    (raw : BoundedFrequency d m → Matrix Y Y F)
    {bad : ℕ} {ε : ℝ}
    (hphys : ∀ w, ∀ σ : F ≃ₐ[K] F, ∃ D B : Matrix Y Y ℂ,
      (raw w).map (τ.comp σ.toRingEquiv.toRingHom) =
        shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J) 1
          (fun x => physicalJet (flattenShift n) period t mark (-w.val)
            (fullGridPerm label hi ho Q hf σ x)) + D + B ∧
      D.rank ≤ bad ∧ ∀ i j, ‖B i j‖ ≤ ε) :
    let e := divisionJetEquiv n N J
    ∀ χ : G → G →* Fˣ, (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : Fin k × β) (w : BoundedFrequency d m), ∃ D B : Matrix X X ℂ,
      ((raw w).submatrix e e).map τ =
        frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
          (fun _ => shiftBasisMatrix (flattenShift n) period t mark) J r w + D + B ∧
      D.rank ≤ bad ∧ ∀ i j, ‖B i j‖ ≤ ε := by
  intro e χ hχ r w
  exact divisionLeft period t mark τ ζ hζ label hi ho Q hf χ hχ r w (raw w) (hphys w)

end
end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.divisionLeft
#print axioms Q484.ChartPhysical.divisionLeftFamily

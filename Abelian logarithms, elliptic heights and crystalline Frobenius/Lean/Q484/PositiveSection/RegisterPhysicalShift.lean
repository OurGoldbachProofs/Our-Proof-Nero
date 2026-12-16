import Q484.Readout.ShiftPhysical
import Q484.Upper.TowerActive

namespace Q484.PositiveSection
open Q484.Smooth Q484.Readout Q484.Arch Q484.Upper
open scoped Classical Fin.CommRing
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem registerPhysicalShift {K L E V T β : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup E] [DistribMulAction (L ≃ₐ[K] L) E] [AddCommGroup V] [Module ℂ V]
    {N n d k r : ℕ} [NeZero N]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ y : E, N • y = 0 → ∃ v, label v = y)
    (Q : E) (hf : ∀ σ : L ≃ₐ[K] L, σ • (N • Q) = N • Q)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (τ : L →+* ℂ) (m J bad : ℕ) (ε : ℝ)
    (idx : Fin r ≃ Fin k × β × Fin d) (slot : T → Fin k ↪ Fin r)
    (raw : (T × ((Fin k → ℤ) ⊕ Finset (Fin k))) × (Fin k × β) →
      Matrix (JetIndex d J × FullGrid (Fin n) N) (JetIndex d J × FullGrid (Fin n) N) L)
    (hphys : ∀ w, ∀ σ : L ≃ₐ[K] L,
      ∃ M₀ E₀ : Matrix (JetIndex d J × FullGrid (Fin n) N)
        (JetIndex d J × FullGrid (Fin n) N) ℂ, (raw w).map (τ.comp σ.toRingEquiv.toRingHom) =
        shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J) 1
          (fun x => physicalJet (N := N) h period t mark
            (fun i => -towerShift slot m w.1 (idx.symm (w.2.1,w.2.2,i)))
            (fullGridPerm label hi ho Q hf σ x)) + M₀ + E₀ ∧
        M₀.rank ≤ bad * (jetIndices d J).card ∧ ∀ y x, ‖E₀ y x‖ ≤ ε)
    (χ₀ : Multiplicative (FullGrid (Fin n) N) → Multiplicative (FullGrid (Fin n) N) →* Lˣ)
    (hpair : ∀ (hq : Function.Bijective (fun x => (shiftQ h N x).toAdd))
        (u : Fin d → ℤ) (y : Multiplicative (FullGrid (Fin n) N)),
      τ (globalShiftChar χ₀ (fun x => (shiftQ h N x).toAdd) hq (fun j => (u j : ZMod N)) y : L) =
        Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (shiftMark (shiftBaseMark h) u)
          (shiftFreq (shiftBaseFreq h) u) y.toAdd).val / N))
    (hq : ∀ _ : Fin k × β, Function.Bijective (fun x => (shiftQ h N x).toAdd))
    (t₀ : T) (z : Fin k → ℤ) (hz : ∀ i, (z i).natAbs ≤ m) (a : Fin k × β) :
    ∃ M₀ E₀ : Matrix (JetIndex d J × Multiplicative (FullGrid (Fin n) N))
        (JetIndex d J × Multiplicative (FullGrid (Fin n) N)) ℂ,
      (raw ((t₀,.inl z),a)).map τ =
        globalShiftIdeal τ J (fun _ => χ₀) (fun _ x => (shiftQ h N x).toAdd) hq
          (fun _ => shiftBasisMatrix h period t mark) idx (activeShift (slot t₀) z) a + M₀ + E₀ ∧
      M₀.rank ≤ bad * (jetIndices d J).card ∧ ∀ i j, ‖E₀ i j‖ ≤ ε := by
  obtain ⟨M₀,E₀,he,hr,hε⟩ := hphys ((t₀,.inl z),a) 1
  have hi₀ : (inferInstance : Fintype (JetIndex d J × FullGrid (Fin n) N)) =
      (inferInstance : Fintype (JetIndex d J × Multiplicative (FullGrid (Fin n) N))) :=
    Subsingleton.elim _ _
  have hr' := (congrArg (fun inst : Fintype (JetIndex d J × FullGrid (Fin n) N) =>
    @Matrix.rank _ _ ℂ inst _ M₀) hi₀).symm.le.trans hr
  refine ⟨M₀,E₀,?_,hr',hε⟩
  let b := fun i => -activeShift (slot t₀) z (idx.symm (a.1,a.2,i))
  have hp (y : Multiplicative (FullGrid (Fin n) N)) :
      τ (globalShiftChar χ₀ (fun x => (shiftQ h N x).toAdd) (hq a)
        (fun j => (b j : ZMod N)) y : L) =
      Complex.exp (2 * Real.pi * Complex.I *
        (gridCharacterResidue (shiftMark (shiftBaseMark h) b) (shiftFreq (shiftBaseFreq h) b)
          (fullGridPerm label hi ho Q hf 1 y.toAdd)).val / N) := by
    rw [map_one, Equiv.Perm.one_apply]
    exact hpair (hq a) b y
  have hx := shiftLetter_eq label hi ho Q hf 1 h J (shiftBasisForm h period t)
    (shiftBasisDelta h period t mark) (h.symm (.inl ())) (shiftBlock h) b _ hp
  have ht : τ.comp (1 : L ≃ₐ[K] L).toRingEquiv.toRingHom = τ := RingHom.ext (fun _ => rfl)
  rw [ht] at he
  simp only [towerShift_active slot m t₀ z hz] at he
  refine he.trans ?_
  simpa only [globalShiftIdeal, shiftBasisMatrix, physicalJet, b, Int.cast_neg]
    using congrArg (fun W => W + M₀ + E₀) hx.symm

end Q484.PositiveSection
#print axioms Q484.PositiveSection.registerPhysicalShift

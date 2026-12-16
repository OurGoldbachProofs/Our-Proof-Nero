import Q484.Spectral.SweepChecks

namespace Q484.Spectral

open scoped Classical

/-- Contract internal words, keeping the signed amplitude on each feasible
configuration. The external support contains only pairs of boundary words. -/
noncomputable def signedContraction {X W Y : Type*} [Fintype W]
    (valid : X → W → Prop) (readout : W → Y) (sign : X → W → ℤˣ)
    (pair : X × Y) : ℤ :=
  ∑ w, if valid pair.1 w ∧ readout w = pair.2 then (sign pair.1 w : ℤ) else 0

theorem signed_projection {X W Y : Type*} [Fintype W]
    (valid : X → W → Prop) (readout : W → Y) (sign : X → W → ℤˣ)
    (unique : ∀ x, ∃! w, valid x w) :
    Function.Bijective (fun a : Function.support (signedContraction valid readout sign) =>
      a.val.1) ∧
    ∀ a : Function.support (signedContraction valid readout sign),
      IsUnit (signedContraction valid readout sign a.val) := by
  have eval (x : X) (y : Y) (w : W) (hw : valid x w) :
      signedContraction valid readout sign (x,y) =
        if readout w = y then (sign x w : ℤ) else 0 := by
    unfold signedContraction
    rw [Finset.sum_eq_single w]
    · simp [hw]
    · intro z _ hne
      have hz : ¬ valid x z := fun h => hne ((unique x).unique h hw)
      simp [hz]
    · simp
  have recover (x : X) (y : Y) (w : W) (hw : valid x w)
      (hs : signedContraction valid readout sign (x,y) ≠ 0) : readout w = y := by
    by_contra h
    exact hs ((eval x y w hw).trans (if_neg h))
  constructor
  · constructor
    · rintro ⟨⟨x,y⟩,hy⟩ ⟨⟨x',y'⟩,hy'⟩ h
      change x = x' at h
      subst x'
      obtain ⟨w, hw, _⟩ := unique x
      exact Subtype.ext (Prod.ext rfl ((recover x y w hw hy).symm.trans (recover x y' w hw hy')))
    · intro x
      obtain ⟨w, hw, _⟩ := unique x
      refine ⟨⟨(x, readout w), ?_⟩, rfl⟩
      change signedContraction valid readout sign (x, readout w) ≠ 0
      rw [eval x _ w hw, if_pos rfl]
      exact Units.ne_zero _
  · rintro ⟨⟨x,y⟩,hy⟩
    obtain ⟨w, hw, _⟩ := unique x
    change IsUnit (signedContraction valid readout sign (x,y))
    rw [eval x y w hw, if_pos (recover x y w hw hy)]
    exact Units.isUnit _

/-- Appendix B, lines 5148–5164. Boundary ports are indexed independently
by B. The visible outputs are permuted copies of distinguished symbols.
The unit weight can be any product of the endpoint signs. -/
theorem modular_signed_projection {I P B O : Type*} [Fintype I] [Fintype P]
    (m : ℕ) [NeZero m] (score : I → ℝ)
    (source : (i : I) → P → B ⊕ {j : I // score i < score j})
    (outCell outCheck : I → Equiv.Perm (ZMod m))
    (inCell inCheck : I → P → Equiv.Perm (ZMod m))
    (visible : O → I) (perm : O → Equiv.Perm (ZMod m))
    (sign : (B → ZMod m) → (I → ZMod m) → ℤˣ) :
    let valid := fun (x : B → ZMod m) (w : I → ZMod m) => ∀ i,
      outCheck i (outCell i (w i)) +
        (∑ p : P, inCheck i p (inCell i p
          (((source i p).map x id).elim id (fun j => w j.val)))) = 0
    let readout := fun (w : I → ZMod m) (o : O) => perm o (w (visible o))
    Function.Bijective (fun a : Function.support (signedContraction valid readout sign) =>
      a.val.1) ∧
    ∀ a : Function.support (signedContraction valid readout sign),
      IsUnit (signedContraction valid readout sign a.val) := by
  intro valid readout
  apply signed_projection
  intro x
  exact modular_sweep_unique m score (fun i p => (source i p).map x id)
    outCell outCheck inCell inCheck

end Q484.Spectral

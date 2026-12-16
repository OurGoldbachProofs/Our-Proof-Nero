import Q484.NodeVary.JetPairing
import Q484.Readout.NodeCenters

namespace Q484.ChartPhysical
open Q484.Smooth Q484.Main Q484.Readout Q484.FourierCut Q484.Stopping
open scoped Fin.CommRing
set_option maxHeartbeats 1800000

theorem signedPairing {n N : ℕ} [NeZero N] (p : Equiv.Perm (Fin n → ZMod N))
    (hp : ∀ x y, p (x+y) = p x + p y) :
    let G := Multiplicative (FullGrid (Fin n) N)
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    ∃ (χ : G → G →* ℂˣ) (q : G ≃ (Fin d → Fin N)), Function.Injective χ ∧
      ∀ x g (a : Fin d → ℕ), (χ x g : ℂ) =
        realPhase (Q484.FourierCut.gridPoint (flattenOne n N (nodeCenterPerm p g.toAdd)))
          (fun i => ((q x i).val : ℤ) + (N : ℤ) * a i) := by
  intro G d
  obtain ⟨χ,hi,_,hpair⟩ := NodeVary.jetPairing n (N := N) (RingHom.id ℂ) _
    (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one rfl
  let f : G → Fin d → ZMod N := fun x => (shiftQ (flattenShift n) N x).toAdd
  have hf : Function.Bijective f := (shiftQ (flattenShift n) N).bijective
  let q : G ≃ (Fin d → Fin N) := (Equiv.ofBijective f hf).trans
    (Equiv.piCongrRight fun _ => gridResidueEquiv N)
  have hzero : p 0 = 0 := by
    have h := hp 0 0
    rw [zero_add] at h
    exact (add_left_cancel ((add_zero (p 0)).trans h)).symm
  let perm : G →* G := {
    toFun := fun g => Multiplicative.ofAdd (nodeCenterPerm p g.toAdd)
    map_one' := by
      change nodeCenterPerm p 0 = 0
      exact Prod.ext rfl (Prod.ext hzero (funext fun _ => hzero))
    map_mul' := by
      intro x y
      change nodeCenterPerm p (x.toAdd + y.toAdd) =
        nodeCenterPerm p x.toAdd + nodeCenterPerm p y.toAdd
      exact Prod.ext rfl (Prod.ext (hp _ _) (funext fun _ => hp _ _)) }
  have hs : Function.Surjective perm := by
    intro g
    exact ⟨Multiplicative.ofAdd ((nodeCenterPerm p).symm g.toAdd),
      congrArg Multiplicative.ofAdd ((nodeCenterPerm p).apply_symm_apply g.toAdd)⟩
  refine ⟨fun x => (χ x).comp perm, q, ?_, ?_⟩
  · intro x y h
    apply hi
    apply MonoidHom.ext
    intro g
    obtain ⟨z,rfl⟩ := hs g
    exact DFunLike.congr_fun h z
  intro x g a
  let b := fun i => ((q x i).val : ℤ) + (N : ℤ) * a i
  have hb : (fun j => (b j : ZMod N)) = f x := by
    funext j
    change (((((f x j).val : ℤ) + (N : ℤ) * a j : ℤ)) : ZMod N) = _
    simp
  have he : (Equiv.ofBijective f hf).symm (f x) = x :=
    (Equiv.ofBijective f hf).symm_apply_apply x
  have h := hpair hf b (perm g)
  change (globalShiftChar χ f hf (fun j => (b j : ZMod N)) (perm g) : ℂ) = _ at h
  unfold globalShiftChar at h
  rw [hb, he] at h
  rw [realPhase_shift]
  exact h

#print axioms signedPairing
end Q484.ChartPhysical

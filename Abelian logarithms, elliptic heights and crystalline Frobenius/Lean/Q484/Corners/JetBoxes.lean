import Q484.Corners.Cross
import Q484.Smooth.GlobalJetLift

noncomputable section
namespace Q484.Corners
open Q484.Smooth

variable {α β G : Type} {d N k J : ℕ} [NeZero N]
    (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r))
    (e : Fin k ≃ α × β × Fin d)

def jetOrigin (N : ℕ) (e : Fin k ≃ α × β × Fin d)
    (w : α × β → JetIndex d J) (i : Fin k) : ℤ :=
  (N : ℤ) * ((w ((e i).1,(e i).2.1)).val (e i).2.2 : ℤ)

/-- Flatten the residue coordinates only. The outer jet remains fixed in each box. -/
def jetBoxEquiv (J : ℕ) :
    ((α × β → JetIndex d J) × (Fin k → Fin N)) ≃ (α × β → JetIndex d J × G) where
  toFun x r := (x.1 r, (Equiv.ofBijective (q r) (hq r)).symm
    (fun j => ((x.2 (e.symm (r.1,r.2,j))).val : ZMod N)))
  invFun f := (fun r => (f r).1, fun i =>
    let r := ((e i).1,(e i).2.1)
    ⟨(q r (f r).2 (e i).2.2).val, ZMod.val_lt _⟩)
  left_inv x := by
    apply Prod.ext
    · rfl
    · funext i
      apply Fin.ext
      let r := ((e i).1,(e i).2.1)
      let v := fun j => ((x.2 (e.symm (r.1,r.2,j))).val : ZMod N)
      have h : q r ((Equiv.ofBijective (q r) (hq r)).symm v) = v :=
        (Equiv.ofBijective (q r) (hq r)).apply_symm_apply v
      change (q r ((Equiv.ofBijective (q r) (hq r)).symm v) (e i).2.2).val = (x.2 i).val
      rw [h]
      change ((↑(x.2 (e.symm (e i))).val : ZMod N)).val = (x.2 i).val
      rw [e.symm_apply_apply, ZMod.val_natCast, Nat.mod_eq_of_lt (x.2 i).isLt]
  right_inv f := by
    funext r
    apply Prod.ext
    · rfl
    · apply (hq r).1
      let v := fun i : Fin k => q ((e i).1,(e i).2.1) (f ((e i).1,(e i).2.1)).2 (e i).2.2
      let u := fun j => ((v (e.symm (r.1,r.2,j))).val : ZMod N)
      change q r ((Equiv.ofBijective (q r) (hq r)).symm u) = q r (f r).2
      refine ((Equiv.ofBijective (q r) (hq r)).apply_symm_apply u).trans ?_
      funext j
      simp [u, v, ZMod.natCast_zmod_val]

theorem jetBox_lift (x : (α × β → JetIndex d J) × (Fin k → Fin N)) (i : Fin k) :
    fullJetLift q (jetBoxEquiv q hq e J x) (e i) = boxPosition (jetOrigin N e) x i := by
  let r := ((e i).1,(e i).2.1)
  let v := fun j => ((x.2 (e.symm (r.1,r.2,j))).val : ZMod N)
  have h : q r (jetBoxEquiv q hq e J x r).2 = v :=
    (Equiv.ofBijective (q r) (hq r)).apply_symm_apply v
  change ((q r (jetBoxEquiv q hq e J x r).2 (e i).2.2).val : ℤ) + jetOrigin N e x.1 i =
    jetOrigin N e x.1 i + (x.2 i).val
  rw [h, add_comm]
  change jetOrigin N e x.1 i + (((↑(x.2 (e.symm (e i))).val : ZMod N)).val : ℤ) = _
  rw [e.symm_apply_apply, ZMod.val_natCast, Nat.mod_eq_of_lt (x.2 i).isLt]

theorem jetBox_injective :
    Function.Injective (boxPosition (N := N) (jetOrigin (J := J) N e)) := by
  intro x y h
  have hres : x.2 = y.2 := by
    funext i
    apply Fin.ext
    have ht := congrArg (fun z : ℤ => (z : ZMod N)) (congrFun h i)
    have hu : ((x.2 i).val : ZMod N) = ((y.2 i).val : ZMod N) := by
      simpa [boxPosition, jetOrigin] using ht
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (x.2 i).isLt,
      Nat.mod_eq_of_lt (y.2 i).isLt] using congrArg ZMod.val hu
  refine Prod.ext ?_ hres
  funext r
  apply Subtype.ext
  funext j
  have ht := congrFun h (e.symm (r.1,r.2,j))
  simp only [boxPosition, jetOrigin, e.apply_symm_apply, hres, add_left_inj] at ht
  have hn : (N : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  exact_mod_cast mul_left_cancel₀ hn ht

end Q484.Corners

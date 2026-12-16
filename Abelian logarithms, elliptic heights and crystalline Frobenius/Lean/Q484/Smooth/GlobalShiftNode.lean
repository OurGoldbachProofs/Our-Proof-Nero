import Q484.Smooth.GlobalJetLift

namespace Q484.Smooth
open Matrix

variable {α β G I : Type} {d N J : ℕ} [NeZero N]
    (q : α × β → G → Fin d → ZMod N) (e : I ≃ α × β × Fin d)
    (b : I → ℤ) {f f' : α × β → JetIndex d J × G}

theorem globalShiftNode_one (M : Matrix (Fin d) (Fin d) ℂ)
    (q : G → Fin d → ZMod N) (b : Fin d → ℤ) {f f' : JetIndex d J × G}
    (hf : ∀ j, ((q f.2 j).val : ℤ) + (N : ℤ) * (f.1.val j : ℤ) =
      ((q f'.2 j).val : ℤ) + (N : ℤ) * (f'.1.val j : ℤ) + b j) :
    simplexNode M (q f'.2) f'.1 =
      simplexNode M (q f.2) f.1 + M *ᵥ (fun i => -(b i : ℂ)) := by
  unfold simplexNode
  rw [← Matrix.mulVec_add]
  apply congrArg (fun v => M *ᵥ v)
  funext i
  have h := congrArg (fun z : ℤ => (z : ℂ)) (hf i)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast] at h
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [h,add_neg_cancel_right]

theorem globalShiftResidue_one (q : G → Fin d → ZMod N) (b : Fin d → ℤ)
    {f f' : JetIndex d J × G}
    (hf : ∀ j, ((q f.2 j).val : ℤ) + (N : ℤ) * (f.1.val j : ℤ) =
      ((q f'.2 j).val : ℤ) + (N : ℤ) * (f'.1.val j : ℤ) + b j) :
    q f'.2 = q f.2 + (fun i => -(b i : ZMod N)) := by
  funext i
  have h := congrArg (fun z : ℤ => (z : ZMod N)) (hf i)
  simp at h
  simp [h]



theorem globalShiftNode (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (hf : fullJetLift q f = fullJetLift q f' + b ∘ e.symm) (r : α × β) :
    simplexNode (M r) (q r (f' r).2) (f' r).1 =
      simplexNode (M r) (q r (f r).2) (f r).1 +
        M r *ᵥ (fun i => -(b (e.symm (r.1,r.2,i)) : ℂ)) := by
  exact globalShiftNode_one (M r) (q r) (fun i => b (e.symm (r.1,r.2,i)))
    (f := f r) (f' := f' r) (fun i => congrFun hf (r.1,r.2,i))
theorem globalShiftResidue
    (hf : fullJetLift q f = fullJetLift q f' + b ∘ e.symm) (r : α × β) :
    q r (f' r).2 = q r (f r).2 + (fun i => -(b (e.symm (r.1,r.2,i)) : ZMod N)) := by
  exact globalShiftResidue_one (q r) (fun i => b (e.symm (r.1,r.2,i)))
    (f := f r) (f' := f' r) (fun i => congrFun hf (r.1,r.2,i))

end Q484.Smooth

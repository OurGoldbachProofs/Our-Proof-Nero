import Q484.JointCrystal.CurveFrameBad
import Q484.JointCrystal.CurveRationalFrame

namespace Q484.JointCrystal
open Q484.Height
variable {A H L : Type} [AddCommGroup A] [AddCommGroup H] [Field L]
    (N : ℕ) [Finite (killedBy N A)] (s : H →+ A)
    (ψ : nPullback N s ≃+ (A × Additive Lˣ))
    (w : killedBy N A → killedBy N (Additive Lˣ))

/-- In the punctured line bundle the rational section at Nz equals the
rigid section times g(z). Extract the fibre coefficient by subtraction. -/
noncomputable def curve_divisor_frame (t : A)
    (i : Additive Lˣ →+ H) (hi : Function.Injective i)
    (base : ∀ x, (ψ x).1 = nPullbackPr N s x)
    (kernel : ∀ u, (ψ.symm (0,u)).val.2 = i u)
    (r : A → H) (g : A → Lˣ)
    (trivial : ∀ z : A, ¬ (N • z = t ∨ N • z = 0) →
      r (N • z) = (ψ.symm (z,0)).val.2 + i (Additive.ofMul (g z)))
    (ratio : ∀ a : killedBy N A, ∀ z : A,
      ¬ (N • z = t ∨ N • z = 0) → (w a).val.toMul = g z / g (z + a.val)) :
    CurveRationalFrame N s ψ w where
  bad := {z | N • z = t ∨ N • z = 0}
  finite := curve_frame_bad A N t
  g := g
  coefficient := fun h => (Function.invFun i (h - r (s h))).toMul
  read := by
    intro x hx
    have split : (x.val.1,(ψ x).2) = ψ x := Prod.ext (base x).symm rfl
    have eq : x.val.2 = (ψ.symm (x.val.1,0)).val.2 + i (ψ x).2 := by
      rw [← kernel]
      have hh : ψ.symm (x.val.1,0) + ψ.symm (0,(ψ x).2) = x := by
        rw [← map_add,show (x.val.1,(0 : Additive Lˣ)) + (0,(ψ x).2) = ψ x by
          simpa only [Prod.mk_add_mk, add_zero, zero_add] using split, ψ.symm_apply_apply]
      exact congrArg (fun y : nPullback N s => y.val.2) hh.symm
    have hx' : s x.val.2 = N • x.val.1 := x.property.symm
    have diff : x.val.2 - r (s x.val.2) = i ((ψ x).2 - Additive.ofMul (g x.val.1)) := by
      rw [hx',trivial _ hx,eq,map_sub,add_sub_add_left_eq_sub]
    rw [diff,Function.leftInverse_invFun hi]
    change (ψ x).2.toMul = (ψ x).2.toMul / g x.val.1 * g x.val.1
    rw [div_mul_cancel]
  ratio := fun a z hz _ => ratio a z hz

end Q484.JointCrystal

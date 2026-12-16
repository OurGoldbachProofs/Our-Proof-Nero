import Q484.Readout.GridComplete
import Q484.Readout.AnalyticRows

namespace Q484.Readout

abbrev GridPoints (I : Type) (N : ℕ) {E : Type*} [AddCommGroup E] (Q : E) :=
  {p : Fin N × E × (I → E) // N • p.2.1 = p.1.val • (N • Q) ∧ ∀ j, N • p.2.2 j = 0}

variable {I : Type} {N : ℕ} {E : Type*} [AddCommGroup E]
  (Q : E) (label : (I → ZMod N) →+ E)

private theorem grid_label_zero (v : I → ZMod N) : N • label v = 0 := by
  have h : N • v = 0 := by
    funext i
    simp [Pi.smul_apply, nsmul_eq_mul]
  rw [← map_nsmul, h, map_zero]

def gridPoint (x : FullGrid I N) : GridPoints I N Q :=
  ⟨(x.1, x.1.val • Q + label x.2.1, fun j => label (x.2.2 j)),
    by
      change N • (x.1.val • Q + label x.2.1) = x.1.val • (N • Q)
      rw [smul_add, smul_comm N x.1.val, grid_label_zero, add_zero],
    fun j => grid_label_zero label (x.2.2 j)⟩

theorem gridPoint_injective (hi : Function.Injective label) :
    Function.Injective (gridPoint Q label) := by
  rintro ⟨x, v, S⟩ ⟨y, w, T⟩ h
  have he : (x, x.val • Q + label v, fun j => label (S j)) =
      (y, y.val • Q + label w, fun j => label (T j)) := congrArg Subtype.val h
  obtain ⟨rfl, hv, hS⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  have hvw := hi (add_left_cancel hv)
  have hST : S = T := funext fun j => hi (congrFun hS j)
  rw [hvw, hST]

theorem gridPoint_surjective (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t) :
    Function.Surjective (gridPoint Q label) := by
  rintro ⟨⟨x, y, S⟩, hy, hS⟩
  obtain ⟨v, hv⟩ := ho (y - x.val • Q) (by
    change N • y = x.val • (N • Q) at hy
    rw [smul_sub, smul_comm N x.val, hy, sub_self])
  choose T hT using fun j => ho (S j) (hS j)
  refine ⟨(x, v, T), Subtype.ext ?_⟩
  change (x, x.val • Q + label v, fun j => label (T j)) = (x, y, S)
  rw [hv, add_comm, sub_add_cancel, funext hT]

variable (hi : Function.Injective label) (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)

noncomputable def gridPointEquiv : FullGrid I N ≃ GridPoints I N Q :=
  Equiv.ofBijective (gridPoint Q label)
    ⟨gridPoint_injective Q label hi, gridPoint_surjective Q label ho⟩

theorem gridPointEquiv_apply (x : FullGrid I N) :
    (gridPointEquiv Q label hi ho x).val =
      (x.1, x.1.val • Q + label x.2.1, fun j => label (x.2.2 j)) := rfl

end Q484.Readout
